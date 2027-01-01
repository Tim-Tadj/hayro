//! Reading and querying the xref table of a PDF file.

use crate::crypto::{DecryptionError, DecryptionTarget, Decryptor};
use crate::data::{Data, ObjectStreamKey};
use crate::metadata::Metadata;
use crate::object::Name;
use crate::object::ObjectIdentifier;
use crate::object::Stream;
use crate::object::dict::keys::{
    AUTHOR, CREATION_DATE, CREATOR, ENCRYPT, FIRST, ID, INDEX, INFO, KEYWORDS, LENGTH, METADATA,
    MOD_DATE, N, OCPROPERTIES, PAGES, PREV, PRODUCER, ROOT, SIZE, SUBJECT, TITLE, TYPE, VERSION, W,
    XREF_STM,
};
use crate::object::stream::{DataPlace, DecodeFailure};
use crate::object::{Array, MaybeRef, ObjRef};
use crate::object::{DateTime, Dict};
use crate::object::{Object, ObjectLike};
use crate::pdf::PdfVersion;
use crate::reader::Reader;
use crate::reader::{Readable, ReaderContext, ReaderExt};
use crate::sync::{Arc, FxHashMap, Mutex, MutexExt, OnceLock};
use crate::trivia::is_white_space_character;
use crate::util::{find_needle, findr_needle};
use crate::{PdfData, object};
use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::collections::BTreeSet;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::{Deref, Range};

pub(crate) const XREF_ENTRY_LEN: usize = 20;

#[derive(Debug, Copy, Clone)]
pub(crate) enum XRefError {
    Unknown,
    TooLarge,
    Encryption(DecryptionError),
}

pub(crate) fn root_xref(data: PdfData, password: &[u8]) -> Result<XRef, XRefError> {
    let xref_pos = find_last_xref_pos(data.as_ref()).ok_or(XRefError::Unknown)?;
    let (trailer, table) = Table::read(data.as_ref(), xref_pos)?;

    XRef::new(
        data.clone(),
        table,
        XRefInput::TrailerDictData(trailer),
        password,
    )
}

pub(crate) fn fallback(data: PdfData, password: &[u8]) -> Result<XRef, XRefError> {
    let scan = Scan::of(&data, password);
    let table = Table::of_copies(scan.copies);
    XRef::new(data.clone(), table, scan.input?, password)
}

/// Where the numbers before an `obj` start, and what they read as.
fn header_before(before: &[u8]) -> Option<(ObjectIdentifier, usize)> {
    fn digits_back(window: &[u8], mut end: usize) -> (usize, usize) {
        let start = end;
        while end > 0 && window[end - 1].is_ascii_digit() {
            end -= 1;
        }
        (end, start)
    }

    fn white_back(window: &[u8], mut at: usize) -> usize {
        while at > 0 && is_white_space_character(window[at - 1]) {
            at -= 1;
        }
        at
    }

    let from = before.len().saturating_sub(64);
    let window = &before[from..];
    let (gen_from, gen_to) = digits_back(window, white_back(window, window.len()));
    if gen_from == gen_to {
        return None;
    }
    if from + gen_from > 0 && before[from + gen_from - 1].is_ascii_digit() {
        return None;
    }
    let spaced = white_back(window, gen_from);
    if spaced == gen_from {
        return None;
    }
    let (num_from, num_to) = digits_back(window, spaced);
    if num_from == num_to {
        return None;
    }
    if from + num_from > 0 && before[from + num_from - 1].is_ascii_digit() {
        return None;
    }
    if from + num_from > 0 && before[from + num_from - 1].is_ascii_alphabetic() {
        let upto = &before[..from + num_from];
        if !upto.ends_with(b"endobj") && !upto.ends_with(b"endstream") && !upto.ends_with(b"%%EOF")
        {
            return None;
        }
    }
    let text = |range: Range<usize>| core::str::from_utf8(&window[range]).ok();
    let generation: i32 = text(gen_from..gen_to)?.parse().ok()?;
    let number: u32 = text(num_from..num_to)?.parse().ok()?;
    Some((ObjectIdentifier::new(number, generation), from + num_from))
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct Header {
    id: ObjectIdentifier,
    pub(crate) offset: usize,
    pub(crate) is_plain: bool,
}

fn at_line_start(before: &[u8]) -> bool {
    let blanks = before
        .iter()
        .rev()
        .take_while(|b| matches!(b, b' ' | b'\t'))
        .count();
    let line = &before[..before.len() - blanks];
    line.is_empty()
        || line.ends_with(b"\n")
        || line.ends_with(b"\r")
        || line.ends_with(b"endobj")
        || line.ends_with(b"%%EOF")
}

fn value_starts(after: &[u8]) -> bool {
    let mut reader = Reader::new(after);
    reader.skip_white_spaces_and_comments();
    match reader.peek_byte() {
        Some(b) => {
            b.is_ascii_digit()
                || matches!(
                    b,
                    b'-' | b'+' | b'.' | b'/' | b'<' | b'[' | b'(' | b't' | b'f' | b'n'
                )
        }
        None => false,
    }
}

/// Whether an object's value is at `at`, not the end of the object, garbage or the next object.
fn is_value(data: &[u8], at: usize) -> bool {
    value_starts(&data[at..]) && header_at(data, at).is_none()
}

/// Every header outside a comment, in file order. Between objects each counts, in the text of one
/// only the plain ones.
pub(crate) fn headers(data: &[u8]) -> impl Iterator<Item = Header> {
    let mut pos = 0;
    let mut scanned = 0;
    let mut in_comment = false;
    core::iter::from_fn(move || {
        while let Some(at) = find_needle(&data[pos..], b"obj") {
            let at = pos + at;
            pos = at + 1;
            let mut i = scanned;
            while i < at {
                match data[i] {
                    b'%' if data[i..].starts_with(b"%%EOF") => {
                        in_comment = false;
                        i += 1;
                    }
                    b'%' => in_comment = true,
                    b'\n' | b'\r' => in_comment = false,
                    _ => {
                        if data[i..].starts_with(b"endobj") {
                            in_comment = false;
                        }
                    }
                }
                i += 1;
            }
            scanned = at;
            if in_comment {
                continue;
            }
            if let Some((id, start)) = header_before(&data[..at]) {
                let is_plain = at_line_start(&data[..start]) && value_starts(&data[at + 3..]);
                return Some(Header {
                    id,
                    offset: start,
                    is_plain,
                });
            }
        }
        None
    })
}

#[derive(Debug, Clone, Copy)]
struct Copy {
    id: ObjectIdentifier,
    offset: usize,
    past: usize,
    /// Where its value ends.
    end: usize,
    readable: bool,
    /// Whether it is a stream without an end, or in one. It counts only without one that reads.
    is_torn: bool,
    /// Whether it is a stream whose length doesn't lead to its end.
    is_open: bool,
    packed: Option<Packed>,
    in_doubt: bool,
}

#[derive(Debug, Clone, Copy)]
struct Packed {
    index: u32,
    marks: RootMarks,
}

/// What tells a document's root from other dictionaries.
#[derive(Debug, Clone, Copy, Default)]
struct RootMarks {
    has_pages: bool,
    is_catalog: bool,
}

impl RootMarks {
    fn of(dict: &Dict<'_>) -> Self {
        Self {
            has_pages: dict.contains_key(PAGES),
            is_catalog: dict.get::<Name<'_>>(TYPE).as_deref() == Some(b"Catalog"),
        }
    }
}

impl Copy {
    /// Of the copies that read the highest counts: the newest, and one in doubt only without others.
    fn rank(&self) -> (bool, usize) {
        (!self.in_doubt, self.offset)
    }

    fn is_certain(&self) -> bool {
        self.readable && !self.in_doubt
    }

    fn entry(&self) -> EntryType {
        match self.packed {
            Some(packed) => EntryType::StreamCopy(self.offset, packed.index),
            None => EntryType::Normal(self.offset),
        }
    }

    /// Of a stream too, as its end isn't searched for.
    fn root_marks(&self, data: &[u8]) -> RootMarks {
        if let Some(packed) = self.packed {
            return packed.marks;
        }
        let dict = value_at(data, self.offset, self.id)
            .and_then(|mut value| value.read(&ReaderContext::dummy()));
        dict.map_or_else(RootMarks::default, |dict| RootMarks::of(&dict))
    }
}

/// What the object behind a header takes of the file.
struct Extent {
    past: usize,
    /// Where its value ends.
    end: usize,
    is_torn: bool,
    /// Where its data starts if it is a stream, or else its end.
    text: usize,
    /// Whether it is a stream whose length doesn't lead to its end.
    is_open: bool,
    /// Where the dictionary of a stream ends, and the object that its length is.
    borrowed: Option<(usize, ObjRef)>,
}

/// A reader at the value of the object `id`, if that begins at `offset`.
fn value_at(data: &[u8], offset: usize, id: ObjectIdentifier) -> Option<Reader<'_>> {
    header_at(data, offset).filter(|header| *header == id)?;
    let mut reader = Reader::new(data);
    reader.jump(offset);
    reader.read_without_context::<ObjectIdentifier>()?;
    reader.skip_white_spaces_and_comments();
    is_value(data, reader.offset()).then_some(reader)
}

/// `last` is where the last header of each object is.
fn extent(
    data: &[u8],
    header: &Header,
    last: &FxHashMap<ObjectIdentifier, usize>,
) -> Option<Extent> {
    let ctx = ReaderContext::dummy();
    let mut reader = value_at(data, header.offset, header.id)?;
    let mut stream = reader.clone();
    if let Some(dict) = stream.read_with_context::<Dict<'_>>(&ctx)
        && let length = length_by(&dict, data, last).or_else(|| dict.get(LENGTH))
        && let borrowed = dict.get_ref(LENGTH).map(|id| (stream.offset(), id))
        && let Some(place) = DataPlace::read(&mut stream, length)
    {
        let end = stream.offset();
        stream.skip_white_spaces();
        stream.forward_tag(b"endobj");
        return Some(Extent {
            past: match place.is_open {
                true => place.start,
                false => stream.offset(),
            },
            end,
            is_torn: place.is_torn,
            text: place.start,
            is_open: place.is_open,
            borrowed,
        });
    }
    reader.read_indirect::<Object<'_>>(&ctx)?;
    let end = reader.offset();
    reader.skip_white_spaces_and_comments();
    reader.forward_tag(b"endobj");
    Some(Extent {
        past: reader.offset(),
        end,
        is_torn: false,
        text: reader.offset(),
        is_open: false,
        borrowed: None,
    })
}

/// The length of a stream that is an object of its own.
fn length_by(
    dict: &Dict<'_>,
    data: &[u8],
    last: &FxHashMap<ObjectIdentifier, usize>,
) -> Option<usize> {
    let id = dict.get_ref(LENGTH)?.into();
    value_at(data, *last.get(&id)?, id)?.read_without_context()
}

/// A part of the file in doubt, as the stream that it begins with has no confirmed length.
#[derive(Debug)]
struct Doubt {
    part: Range<usize>,
    /// Where the dictionary of the stream ends, and the object that its length is.
    borrowed: Option<(usize, ObjRef)>,
}

/// The streams without a confirmed length, for a walk through the file. Each is closed by an
/// `endstream` that no stream inside it takes. Until then nothing tells its text from the file's.
#[derive(Default)]
struct OpenStreams {
    count: usize,
    searched: usize,
    doubt: Vec<Doubt>,
}

impl OpenStreams {
    fn begin(&mut self, at: usize, borrowed: Option<(usize, ObjRef)>) {
        if self.count == 0 {
            let part = at..usize::MAX;
            self.doubt.push(Doubt { part, borrowed });
        }
        self.count += 1;
    }

    fn close_until(&mut self, data: &[u8], at: usize) {
        const END: &[u8] = b"endstream";
        while self.count > 0
            && let Some(rest) = data.get(self.searched..at)
            && let Some(end) = find_needle(rest, END)
        {
            self.searched += end + END.len();
            self.count -= 1;
            if self.count == 0
                && let Some(doubt) = self.doubt.last_mut()
            {
                doubt.part.end = self.searched;
            }
        }
        self.searched = self.searched.max(at);
    }
}

/// Every copy in file order, without the headers inside what reads; those in its text, as an unclosed
/// string may have run over them; and the parts of the file in doubt.
fn walk(data: &[u8], found: &[Header]) -> (Vec<Copy>, Vec<Copy>, Vec<Doubt>) {
    let last = found.iter().map(|header| (header.id, header.offset));
    let last: FxHashMap<_, _> = last.collect();
    let mut open = OpenStreams::default();
    let mut copies: Vec<Copy> = vec![];
    let mut swallowed = vec![];
    let (mut owned, mut text) = (0, 0);
    for header in found {
        let &Header {
            id,
            offset,
            is_plain,
        } = header;
        if offset < owned {
            let owner = copies.last().filter(|_| is_plain && offset < text);
            swallowed.extend(owner.map(|owner| Copy {
                id,
                offset,
                past: offset,
                readable: false,
                is_torn: false,
                ..*owner
            }));
            continue;
        }
        open.close_until(data, offset);
        let in_doubt = open.count > 0;
        if in_doubt && !is_plain {
            continue;
        }
        let extent = extent(data, header, &last);
        owned = extent.as_ref().map_or(offset, |extent| extent.past);
        text = extent.as_ref().map_or(offset, |extent| extent.text);
        open.searched = open.searched.max(owned);
        copies.push(Copy {
            id,
            offset,
            past: owned,
            end: extent.as_ref().map_or(offset, |extent| extent.end),
            readable: extent.as_ref().is_some_and(|extent| !extent.is_torn),
            is_torn: extent.as_ref().is_some_and(|extent| extent.is_torn),
            is_open: extent.as_ref().is_some_and(|extent| extent.is_open),
            packed: None,
            in_doubt,
        });
        if let Some(extent) = extent.filter(|extent| extent.is_open) {
            open.begin(owned, extent.borrowed);
        }
    }
    open.close_until(data, data.len());
    (copies, swallowed, open.doubt)
}

fn in_readable(copies: &[Copy], at: usize) -> bool {
    copies
        .partition_point(|copy| copy.offset <= at)
        .checked_sub(1)
        .map(|index| &copies[index])
        .is_some_and(|copy| (copy.readable || copy.is_torn) && at < copy.past)
}

fn is_in(ranges: &[Range<usize>], at: usize) -> bool {
    let next = ranges.partition_point(|range| range.start <= at);
    next > 0 && at < ranges[next - 1].end
}

fn doubt_at(doubt: &[Doubt], at: usize) -> Option<&Doubt> {
    let next = doubt.partition_point(|doubt| doubt.part.start <= at);
    doubt[..next].last().filter(|doubt| at < doubt.part.end)
}

/// The parts of the file that read, each with what is behind it up to the next if that is no object.
fn known_parts(data: &[u8], plain: &[Copy]) -> Vec<Range<usize>> {
    let certain = plain.iter().filter(|copy| copy.is_certain());
    // The text of an open stream may be that of the next object too.
    let parts = certain.flat_map(|copy| [copy.offset..copy.past, copy.end..copy.end]);
    let mut parts: Vec<_> = parts.chain([0..0, data.len()..data.len()]).collect();
    parts.sort_unstable_by_key(|part| (part.start, part.end));
    for next in 1..parts.len() {
        let gap = parts[next - 1].end..parts[next].start;
        if data.get(gap).is_some_and(holds_no_object) {
            parts[next - 1].end = parts[next].start;
        }
    }
    parts
}

/// Whether there is nothing but tables, blanks and comments, so not even a damaged object.
fn holds_no_object(gap: &[u8]) -> bool {
    let mut reader = Reader::new(gap);
    let mut next = Some(reader.clone());
    while let Some(read) = next {
        reader = read;
        reader.skip_white_spaces_and_comments();
        let mut read = reader.clone();
        let is_known = read.forward_tag(b"endobj").is_some()
            || read.forward_tag(b"startxref").is_some_and(|_| {
                read.skip_white_spaces();
                read.read_without_context::<usize>().is_some()
            })
            || read_xref_table_trailer(&mut read, &ReaderContext::dummy()).is_some();
        next = is_known.then_some(read);
    }
    // Zeros are white space too, but also what a lost part of a file reads as.
    reader.at_end() && !gap.contains(&0)
}

#[derive(Debug, Clone)]
struct Trailer<'a> {
    offset: usize,
    dict: Dict<'a>,
    in_doubt: bool,
}

fn trailers<'a>(data: &'a [u8], copies: &[Copy], doubt: &[Doubt]) -> Vec<Trailer<'a>> {
    let mut found = vec![];
    let mut dict_starts = BTreeSet::new();
    let mut pos = 0;
    while let Some(at) = find_needle(&data[pos..], b"trailer") {
        let at = pos + at;
        pos = at + 1;
        if in_readable(copies, at) {
            continue;
        }
        let mut reader = Reader::new(&data[at + b"trailer".len()..]);
        reader.skip_white_spaces_and_comments();
        dict_starts.insert(at + b"trailer".len() + reader.offset());
        if let Some(dict) = reader.read_with_context::<Dict<'_>>(&ReaderContext::dummy()) {
            found.push(Trailer {
                offset: at,
                dict,
                in_doubt: doubt_at(doubt, at).is_some(),
            });
        }
    }
    for copy in (copies.iter()).filter(|copy| copy.readable || copy.is_torn) {
        if let Some(dict) = stream_dict(data, copy.offset)
            && dict.get::<Name<'_>>(TYPE).as_deref() == Some(b"XRef")
        {
            found.push(Trailer {
                offset: copy.offset,
                dict,
                in_doubt: copy.in_doubt,
            });
        }
    }
    let mut pos = 0;
    while let Some(at) = find_needle(&data[pos..], b"<<") {
        let at = pos + at;
        pos = at + 1;
        if in_readable(copies, at) || dict_starts.contains(&at) {
            continue;
        }
        let mut peek = Reader::new(&data[at + 2..]);
        peek.skip_white_spaces_and_comments();
        if !matches!(peek.peek_byte(), Some(b'/') | Some(b'>')) {
            continue;
        }
        let mut reader = Reader::new(&data[at..]);
        if let Some(dict) = reader.read_with_context::<Dict<'_>>(&ReaderContext::dummy())
            && dict.contains_key(ROOT)
        {
            found.push(Trailer {
                offset: at,
                dict,
                in_doubt: doubt_at(doubt, at).is_some(),
            });
        }
    }
    found.sort_by_key(|trailer| trailer.offset);
    found
}

/// Whether the copy is an object stream, or may be one if its dictionary can't be read.
fn is_object_stream(data: &[u8], copy: &Copy) -> bool {
    const HEAD: usize = 1024;
    if let Some(dict) = stream_dict(data, copy.offset) {
        return dict.get::<Name<'_>>(TYPE).as_deref() == Some(b"ObjStm")
            || (dict.contains_key(N) && dict.contains_key(FIRST));
    }
    let head = &data[copy.offset..data.len().min(copy.offset + HEAD)];
    let end = || find_needle(head, b"endobj").unwrap_or(head.len());
    !copy.readable && find_needle(&head[..end()], b"/ObjStm").is_some()
}

/// The dictionary of the stream at `offset`, without a search for its end.
fn stream_dict(data: &[u8], offset: usize) -> Option<Dict<'_>> {
    let mut reader = Reader::new(&data[offset..]);
    reader.read_without_context::<ObjectIdentifier>()?;
    reader.skip_white_spaces_and_comments();
    let dict = reader.read_with_context::<Dict<'_>>(&ReaderContext::dummy())?;
    reader.skip_white_spaces_and_comments();
    reader.forward_tag(b"stream").map(|_| dict)
}

/// The copies of a file with the objects that one decryptor unpacks.
struct Unpacked {
    decryptor: Option<Decryptor>,
    copies: Copies,
}

impl Unpacked {
    /// `plain` is the file through `copies`, those outside object streams: a stream needs no others.
    fn new(plain: &XRef, copies: &[Copy], streams: &[Copy], decryptor: Option<Decryptor>) -> Self {
        let plain = plain.with_decryptor(decryptor.clone());
        let mut copies = copies.to_vec();
        let mut last_unread_stream = None;
        for copy in streams {
            let stream = plain.unpack(copy.id, copy.entry());
            if stream.is_none() || copy.is_torn {
                last_unread_stream = Some(copy.offset);
            }
            let Some(stream) = stream else {
                continue;
            };
            copies.extend((0..).zip(&stream.members).map(|(index, (number, _))| {
                let value = stream.value(index);
                let object = value.and_then(|mut value| value.read(&ReaderContext::dummy()));
                let marks = match &object {
                    Some(Object::Dict(dict)) => RootMarks::of(dict),
                    _ => RootMarks::default(),
                };
                Copy {
                    id: ObjectIdentifier::new(*number, 0),
                    readable: object.is_some() && !copy.is_torn,
                    is_torn: object.is_some() && copy.is_torn,
                    is_open: false,
                    packed: Some(Packed { index, marks }),
                    in_doubt: copy.in_doubt || copy.is_open,
                    ..*copy
                }
            }));
        }
        Self {
            decryptor,
            copies: Copies::new(copies, last_unread_stream),
        }
    }
}

/// Every copy in a file, and what opens it, as a pure function of the file.
struct Scan<'a> {
    copies: Copies,
    input: Result<XRefInput<'a>, XRefError>,
}

impl<'a> Scan<'a> {
    /// A file has one decryptor, and a damaged one may seem to have some more.
    const DECRYPTORS: usize = 8;

    fn of(data: &'a PdfData, password: &[u8]) -> Self {
        let bytes = data.as_ref();
        let (plain, swallowed, doubt) = walk(bytes, &headers(bytes).collect::<Vec<_>>());
        let found = trailers(bytes, &plain, &doubt);
        let streams = plain.iter().filter(|copy| is_object_stream(bytes, copy));
        let streams: Vec<_> = streams.copied().collect();
        let copies = [plain, swallowed].concat();
        let xref = XRef::of(
            data.clone(),
            Table::of_copies(Copies::new(copies.clone(), None)),
            b"",
        );
        let unpack = |decryptor| Unpacked::new(&xref, &copies, &streams, decryptor);

        let mut error = None;
        let mut took_sound_key = false;
        let mut unpacked: Vec<Unpacked> = vec![];
        let mut first: Option<&Trailer<'a>> = None;
        let mut chosen: Option<(&Trailer<'a>, usize)> = None;
        // In doubt with its root: a sound catalog counts before it.
        let mut doubtful: Option<(&Trailer<'a>, usize)> = None;
        let (in_doubt, sound): (Vec<_>, Vec<_>) =
            found.iter().rev().partition(|trailer| trailer.in_doubt);
        for trailer in sound.into_iter().chain(in_doubt) {
            let decryptor = match trailer_of(trailer.dict.data(), &xref)
                .and_then(|dict| get_decryptor(&dict, password))
            {
                Ok(decryptor) => decryptor,
                Err(why) => {
                    // One in doubt may be another file's, and they come last.
                    if !trailer.in_doubt || !took_sound_key {
                        error.get_or_insert(why);
                    }
                    continue;
                }
            };
            took_sound_key |= !trailer.in_doubt;
            // The last trailer of a linearized file names no root and no key.
            let Some(root) = trailer.dict.get_ref(ROOT) else {
                continue;
            };
            first.get_or_insert(trailer);
            let at = unpacked
                .iter()
                .position(|known| known.decryptor == decryptor);
            let at = at.unwrap_or(unpacked.len());
            if at == Self::DECRYPTORS {
                continue;
            }
            if at == unpacked.len() {
                unpacked.push(unpack(decryptor));
            }
            let root = unpacked[at].copies.reading(root.into()).next();
            match root.filter(|root| root.root_marks(bytes).has_pages) {
                Some(root) if trailer.in_doubt && !root.is_certain() => {
                    doubtful.get_or_insert((trailer, at));
                }
                Some(_) => {
                    chosen = Some((trailer, at));
                    break;
                }
                None => {}
            }
        }

        if unpacked.is_empty() {
            unpacked.push(unpack(None));
        }
        let error = error.filter(|_| chosen.is_none());
        let mut catalog = None;
        if chosen.is_none() {
            let copies = unpacked[0].copies.sorted.iter();
            let reads = copies.filter(|copy| copy.readable || copy.is_torn);
            let catalogs = reads.filter(|copy| copy.root_marks(bytes).is_catalog);
            catalog = (catalogs.copied()).max_by_key(|copy| (copy.readable, copy.rank()));
            if catalog.is_none_or(|copy| !copy.is_certain()) {
                chosen = doubtful;
            }
        }
        let of_trailer = |trailer: &Trailer<'a>| XRefInput::TrailerDictData(trailer.dict.data());
        let input = (chosen.map(|(trailer, _)| of_trailer(trailer)))
            .or(catalog.map(|catalog| XRefInput::RootRef(catalog.id)))
            .or(first.map(of_trailer));
        Self {
            input: error.map_or(input.ok_or(XRefError::Unknown), Err),
            copies: Copies {
                doubt,
                known: known_parts(bytes, &copies),
                ..unpacked.swap_remove(chosen.map_or(0, |(_, at)| at)).copies
            },
        }
    }
}

/// The copies of all objects in a file.
#[derive(Debug, Default)]
struct Copies {
    /// By identifier, those that can't be read before the others, and then by rank.
    sorted: Vec<Copy>,
    /// Where the last object stream is that can't be read.
    last_unread_stream: Option<usize>,
    /// Where the plain copies are that read whole, with a stream's length right and outside doubt.
    whole: Vec<Range<usize>>,
    doubt: Vec<Doubt>,
    /// The parts of the file where no damaged object can be.
    known: Vec<Range<usize>>,
}

impl Copies {
    fn new(mut copies: Vec<Copy>, last_unread_stream: Option<usize>) -> Self {
        copies.sort_by_key(|copy| (copy.id, copy.readable, copy.rank()));
        let is_whole = |copy: &&Copy| copy.packed.is_none() && copy.is_certain() && !copy.is_open;
        let whole = copies.iter().filter(is_whole);
        let mut whole: Vec<_> = whole.map(|copy| copy.offset..copy.past).collect();
        whole.sort_unstable_by_key(|copy| copy.start);
        Self {
            sorted: copies,
            last_unread_stream,
            whole,
            doubt: vec![],
            known: vec![],
        }
    }

    /// The copies of one object that can't be read and those that can, the highest last.
    fn of(&self, id: ObjectIdentifier) -> (&[Copy], &[Copy]) {
        let rest = &self.sorted[self.sorted.partition_point(|copy| copy.id < id)..];
        let copies = &rest[..rest.partition_point(|copy| copy.id == id)];
        copies.split_at(copies.partition_point(|copy| !copy.readable))
    }

    /// The copies of one object that read, the one that counts most first.
    fn reading(&self, id: ObjectIdentifier) -> impl Iterator<Item = &Copy> {
        let (unread, readable) = self.of(id);
        let torn = unread.iter().rev().filter(|copy| copy.is_torn);
        readable.iter().rev().chain(torn)
    }

    /// Where the copy of the object is that counts most, whether or not it can be read.
    fn highest(&self, id: ObjectIdentifier) -> Option<EntryType> {
        let (unread, readable) = self.of(id);
        let both = unread.last().into_iter().chain(readable.last());
        both.max_by_key(|copy| copy.rank()).map(Copy::entry)
    }

    fn ids(&self) -> impl Iterator<Item = ObjectIdentifier> {
        let copies = self.sorted.chunk_by(|a, b| a.id == b.id);
        copies.map(|copies| copies[0].id)
    }

    /// The copy at `offset`, if it can be read.
    fn at(&self, id: ObjectIdentifier, offset: usize) -> Option<&Copy> {
        let (_, copies) = self.of(id);
        let find = |is_sound| {
            copies
                .binary_search_by_key(&(is_sound, offset), Copy::rank)
                .ok()
        };
        find(true).or_else(|| find(false)).map(|at| &copies[at])
    }

    /// Whether a copy that counts more can't be read, or a newer one counts less as it is in doubt.
    fn is_questioned(&self, copy: &Copy) -> bool {
        let (unread, readable) = self.of(copy.id);
        let is_newer_in_doubt = |copies: &[Copy]| {
            let in_doubt = copies.partition_point(|copy| copy.in_doubt);
            copies[..in_doubt]
                .last()
                .is_some_and(|last| last.offset > copy.offset)
        };
        unread.last().is_some_and(|last| last.rank() > copy.rank())
            || !copy.in_doubt && (is_newer_in_doubt(unread) || is_newer_in_doubt(readable))
    }

    /// Whether there is a copy with this number, or may be.
    fn may_hold(&self, number: u32) -> bool {
        let of = |copy: &Copy| copy.id.obj_number;
        self.last_unread_stream.is_some() || self.sorted.binary_search_by_key(&number, of).is_ok()
    }

    /// Whether an object of generation `gen_number` may be in an object stream after `offset` that
    /// can't be read.
    fn may_be_unread_after(&self, gen_number: i32, offset: Option<usize>) -> bool {
        // Object streams hold objects of generation 0 only.
        gen_number == 0 && self.last_unread_stream > offset
    }
}

const DUMMY_XREF: XRef = XRef(Inner::Dummy);

/// An xref table.
#[derive(Debug, Clone)]
pub struct XRef(Inner);

impl XRef {
    fn new(
        data: PdfData,
        table: Table,
        input: XRefInput<'_>,
        password: &[u8],
    ) -> Result<Self, XRefError> {
        // The trailer is read twice, as the catalog can be in an encrypted object stream.
        let xref = Self::of(data, table, password);
        let mut decryptor = match input {
            XRefInput::TrailerDictData(data) => get_decryptor(&trailer_of(data, &xref)?, password)?,
            XRefInput::RootRef(_) => None,
        };
        let mut xref = xref.with_decryptor(decryptor.clone());

        let (trailer_data, has_ocgs, metadata) = match input {
            XRefInput::TrailerDictData(data) => {
                let trailer_dict = trailer_of(data, &xref)?;

                let root_ref = trailer_dict.get_ref(ROOT).ok_or(XRefError::Unknown)?;
                let root = trailer_dict
                    .get::<Dict<'_>>(ROOT)
                    .ok_or(XRefError::Unknown)?;
                let metadata = trailer_dict
                    .get::<Dict<'_>>(INFO)
                    .map(|d| parse_metadata(&d))
                    .unwrap_or_default();
                let pages_ref = root.get_ref(PAGES).ok_or(XRefError::Unknown)?;
                let has_ocgs = root.get::<Dict<'_>>(OCPROPERTIES).is_some();

                if let Some(decryptor) = &mut decryptor
                    && let Some(metadata_ref) = root.get_ref(METADATA)
                {
                    decryptor.set_metadata_id(metadata_ref.into());
                }

                let version = root
                    .get::<Name<'_>>(VERSION)
                    .and_then(|v| PdfVersion::from_bytes(v.deref()));

                let td = TrailerData {
                    pages_ref: pages_ref.into(),
                    root_ref: root_ref.into(),
                    version,
                };

                (td, has_ocgs, metadata)
            }
            XRefInput::RootRef(root_ref) => {
                let root = xref.get::<Dict<'_>>(root_ref).ok_or(XRefError::Unknown)?;
                let pages_ref = root.get_ref(PAGES).ok_or(XRefError::Unknown)?;

                let td = TrailerData {
                    pages_ref: pages_ref.into(),
                    root_ref,
                    version: None,
                };

                (td, false, Metadata::default())
            }
        };

        match &mut xref.0 {
            Inner::Dummy => unreachable!(),
            Inner::Some(r) => {
                let mutable = Arc::make_mut(r);
                mutable.trailer_data = trailer_data;
                mutable.decryptor = decryptor.map(Arc::new);
                mutable.has_ocgs = has_ocgs;
                mutable.metadata = Arc::new(metadata);
            }
        }

        Ok(xref)
    }

    /// The file through `table`, whose trailer isn't read yet.
    fn of(data: PdfData, table: Table, password: &[u8]) -> Self {
        Self(Inner::Some(Arc::new(SomeRepr {
            data: Arc::new(Data::new(data)),
            table: Arc::new(table),
            metadata: Arc::new(Metadata::default()),
            decryptor: None,
            has_ocgs: false,
            password: password.to_vec(),
            trailer_data: TrailerData::dummy(),
        })))
    }

    fn with_decryptor(&self, decryptor: Option<Decryptor>) -> Self {
        let Inner::Some(repr) = &self.0 else {
            return self.clone();
        };
        Self(Inner::Some(Arc::new(SomeRepr {
            data: Arc::new(Data::new(repr.data.get().clone())),
            decryptor: decryptor.map(Arc::new),
            ..SomeRepr::clone(repr)
        })))
    }

    pub(crate) fn dummy() -> &'static Self {
        &DUMMY_XREF
    }

    pub(crate) fn len(&self) -> usize {
        match &self.0 {
            Inner::Dummy => 0,
            Inner::Some(r) => r.table.rows.len(),
        }
    }

    pub(crate) fn trailer_data(&self) -> &TrailerData {
        match &self.0 {
            Inner::Dummy => unreachable!(),
            Inner::Some(r) => &r.trailer_data,
        }
    }

    pub(crate) fn metadata(&self) -> &Metadata {
        match &self.0 {
            Inner::Dummy => unreachable!(),
            Inner::Some(r) => &r.metadata,
        }
    }

    /// Return the object ID of the root dictionary.
    pub fn root_id(&self) -> ObjectIdentifier {
        self.trailer_data().root_ref
    }

    /// Whether the PDF has optional content groups.
    pub fn has_optional_content_groups(&self) -> bool {
        match &self.0 {
            Inner::Dummy => false,
            Inner::Some(r) => r.has_ocgs,
        }
    }

    /// Whether the file was opened by the objects in it, as its table can't be read.
    pub fn is_rebuilt(&self) -> bool {
        match &self.0 {
            Inner::Dummy => false,
            Inner::Some(r) => r.table.by_scan,
        }
    }

    /// What the file has of the object, and the object if it can be read. The answer is the same
    /// whatever was read before.
    pub fn look_up(&self, id: ObjectIdentifier) -> (Found, Option<Object<'_>>) {
        let (found, object) = self.read(id, &ReaderContext::new(self, false));
        (self.placed(found), object.map(|read| read.object))
    }

    /// What the file has of the object.
    pub fn find(&self, id: ObjectIdentifier) -> Found {
        self.placed(self.look(id, &ReaderContext::new(self, false)).0)
    }

    /// Whether the copy that [`Self::find`] gives is a stream without an end, or in one. No row can
    /// make such a copy certain.
    pub fn is_torn(&self, id: ObjectIdentifier) -> bool {
        let (_, object) = self.look(id, &ReaderContext::new(self, false));
        object.is_some_and(|read| read.is_torn)
    }

    /// Whether the file was opened by its table, no part of that misleads, and every row leads to its
    /// object. Reads every object.
    pub fn is_sound(&self) -> bool {
        let Inner::Some(repr) = &self.0 else {
            return false;
        };
        let table = &repr.table;
        !table.by_scan
            && table.meant_by_any(repr.data.get().as_ref()).is_none()
            && (table.rows.keys()).all(|id| matches!(self.find(*id), Found::Row(_)))
    }

    /// Whether the object can't be read though the file has it, or may have it in an object stream
    /// that can't be read.
    pub fn may_have_lost(&self, id: ObjectIdentifier) -> bool {
        matches!(self.find(id), Found::Lost(_))
    }

    /// The bytes of an object in an object stream, unless the next object's offset is damaged or
    /// its bytes could be the rest of an array in this one.
    pub fn packed_object_data(&self, id: ObjectIdentifier) -> Option<&[u8]> {
        let ctx = ReaderContext::new(self, false);
        let entry = self.look(id, &ctx).0.place()?;
        let (stream, index) = self.member(id, entry)?;
        stream.member_data(index)
    }

    /// Where the newest copy of each object stands, whether or not it can be read, so that
    /// [`Self::find`] may give another. One behind a stream with a wrong length counts only without
    /// others. `None` if an object stream can't be read that may hold objects that nothing else
    /// lists.
    pub fn object_places(&self) -> Option<Vec<(ObjectIdentifier, ObjectPlace)>> {
        let Inner::Some(repr) = &self.0 else {
            return None;
        };
        let data = repr.data.get().as_ref();
        let (entries, are_all) = self.entries();
        if !are_all {
            return None;
        }
        let ctx = ReaderContext::new(self, false);
        let mut places = vec![];
        for (id, entry) in entries {
            let leads_there = match entry {
                EntryType::Normal(offset) => header_at(data, offset) == Some(id),
                _ => self.member(id, entry).is_some(),
            };
            let newest = match leads_there {
                true => Some(entry),
                false => match self.look(id, &ctx).0 {
                    Found::Scanned { .. } => self.copies()?.highest(id),
                    found => found.place(),
                },
            };
            places.extend(newest.map(|entry| (id, self.place(entry))));
        }
        Some(places)
    }

    /// Every object that the file has or may have, each with its row, or without a row with the copy
    /// that counts most. And whether these are all.
    fn entries(&self) -> (Vec<(ObjectIdentifier, EntryType)>, bool) {
        let Inner::Some(repr) = &self.0 else {
            return (vec![], false);
        };
        let table = &repr.table;
        let meant = table.meant_by_any(repr.data.get().as_ref());
        let rows = meant.map_or(&table.rows, |meant| &meant.rows);
        let mut entries: Vec<_> = (rows.iter().filter(|_| !table.by_scan))
            .map(|(id, entry)| (*id, *entry))
            .collect();
        if !table.by_scan && !meant.is_some_and(|meant| meant.is_open) {
            return (entries, true);
        }
        let copies = table.copies(repr.data.get(), &repr.password);
        let is_listed = |id: &ObjectIdentifier| {
            meant.is_some_and(|meant| rows.contains_key(id) || !meant.is_in_doubt(id.obj_number))
        };
        let others = copies.ids().filter(|id| !is_listed(id));
        entries.extend(others.filter_map(|id| Some((id, copies.highest(id)?))));
        (entries, copies.last_unread_stream.is_none())
    }

    /// Every object that can be read, also one that only may be in the file.
    pub(crate) fn objects(&self) -> impl IntoIterator<Item = Object<'_>> + '_ {
        let (mut entries, _) = self.entries();
        let offsets: FxHashMap<_, _> = (entries.iter())
            .filter_map(|(id, entry)| match entry {
                EntryType::Normal(offset) => Some((*id, *offset)),
                _ => None,
            })
            .collect();
        entries.sort_by_key(|(_, entry)| match entry {
            EntryType::Normal(offset) => (*offset, 0),
            EntryType::StreamCopy(offset, index) => (*offset, *index),
            EntryType::ObjStream(stream, index) => {
                match offsets.get(&ObjectIdentifier::new(*stream, 0)) {
                    Some(offset) => (*offset, *index),
                    None => (usize::MAX, 0),
                }
            }
        });
        (entries.into_iter()).filter_map(|(id, _)| self.get::<Object<'_>>(id))
    }

    fn copies(&self) -> Option<&Copies> {
        match &self.0 {
            Inner::Dummy => None,
            Inner::Some(repr) => Some(repr.table.copies(repr.data.get(), &repr.password)),
        }
    }

    fn placed(&self, found: Found<EntryType>) -> Found {
        let place = |entry| self.place(entry);
        match found {
            Found::Row(entry) => Found::Row(place(entry)),
            Found::Misnumbered(entry) => Found::Misnumbered(place(entry)),
            Found::Scanned {
                place: entry,
                newer_unread,
            } => Found::Scanned {
                place: place(entry),
                newer_unread,
            },
            Found::Nothing => Found::Nothing,
            Found::Lost(entry) => Found::Lost(entry.map(place)),
        }
    }

    fn place(&self, entry: EntryType) -> ObjectPlace {
        match entry {
            EntryType::Normal(offset) => ObjectPlace::Offset(offset),
            EntryType::ObjStream(stream, index) => ObjectPlace::Packed { stream, index },
            EntryType::StreamCopy(offset, index) => {
                let stream = self.object_stream(ObjectStreamKey::Offset(offset));
                match stream.and_then(|stream| stream.number) {
                    Some(stream) => ObjectPlace::Packed { stream, index },
                    None => ObjectPlace::Replaced,
                }
            }
        }
    }

    fn read<'a>(
        &'a self,
        id: ObjectIdentifier,
        ctx: &ReaderContext<'a>,
    ) -> (Found<EntryType>, Option<ReadObject<'a>>) {
        let (found, object) = self.look(id, ctx);
        let (Inner::Some(repr), Found::Misnumbered(entry @ EntryType::Normal(at))) =
            (&self.0, found)
        else {
            return (found, object);
        };
        let mut ctx = ctx.clone();
        ctx.parent_chain_push(id);
        let header = header_at(repr.data.get().as_ref(), at);
        let read = header.and_then(|header| self.read_at(header, entry, &ctx));
        (found, read)
    }

    /// The object too, but for a misnumbered one: many rows can lead to it.
    fn look<'a>(
        &'a self,
        id: ObjectIdentifier,
        ctx: &ReaderContext<'a>,
    ) -> (Found<EntryType>, Option<ReadObject<'a>>) {
        let Inner::Some(repr) = &self.0 else {
            return (Found::Nothing, None);
        };
        // It is read to read itself.
        if ctx.parent_chain_contains(&id) {
            return (Found::Lost(None), None);
        }
        let mut ctx = ctx.clone();
        ctx.parent_chain_push(id);
        let (table, data) = (&repr.table, repr.data.get().as_ref());
        if table.by_scan {
            return self.look_in_copies(id, false, &ctx);
        }

        let read = |entry: Option<EntryType>| self.read_at(id, entry?, &ctx);
        let mut meant = table.meant_by_newer(data);
        let mut entry = table.row(meant, id);
        let mut object = read(entry);
        if object.is_none() && meant.is_none() {
            // Only now, as the oldest section can be all over a large file.
            meant = table.meant_by_any(data);
            if meant.is_some() {
                entry = table.row(meant, id);
                object = read(entry);
            }
        }
        match (entry, object) {
            (Some(entry), Some(read)) => {
                let is_written = table.rows.get(&id) == Some(&entry);
                let newer_unread = read.newer_unread;
                let found = match is_written && !newer_unread {
                    true => Found::Row(entry),
                    false => Found::Scanned {
                        place: entry,
                        newer_unread,
                    },
                };
                (found, Some(read))
            }
            (Some(entry), None) => self.look_elsewhere(id, entry, meant, &ctx),
            (None, _) if meant.is_some_and(|meant| meant.is_in_doubt(id.obj_number)) => {
                self.look_in_copies(id, true, &ctx)
            }
            (None, _) => (Found::Nothing, None),
        }
    }

    /// The newest copy that reads. If `doubted`, the object may have been freed.
    fn look_in_copies<'a>(
        &'a self,
        id: ObjectIdentifier,
        doubted: bool,
        ctx: &ReaderContext<'a>,
    ) -> (Found<EntryType>, Option<ReadObject<'a>>) {
        let Some(copies) = self.copies() else {
            return (Found::Nothing, None);
        };
        let mut newer_unread = doubted;
        for copy in copies.reading(id) {
            if copy.in_doubt && self.end_around(copy.offset, &copies.doubt, ctx).is_some() {
                continue;
            }
            let entry = copy.entry();
            if let Some(read) = self.read_torn_too(id, entry, ctx) {
                // The scan can't ask for a length by the table.
                let ends_elsewhere = copy.packed.is_none() && copy.end != read.end;
                newer_unread |= read.newer_unread
                    || read.is_torn
                    || ends_elsewhere
                    || copies.is_questioned(copy)
                    || copies.may_be_unread_after(id.gen_number, Some(copy.offset));
                let found = Found::Scanned {
                    place: entry,
                    newer_unread,
                };
                return (found, Some(read));
            }
            newer_unread = true;
        }
        match copies.highest(id) {
            None if !copies.may_be_unread_after(id.gen_number, None) => (Found::Nothing, None),
            newest => (Found::Lost(newest), None),
        }
    }

    /// The end of the stream that `at` is in by a length that the scan couldn't ask for.
    fn end_around(&self, at: usize, doubt: &[Doubt], ctx: &ReaderContext<'_>) -> Option<usize> {
        let Inner::Some(repr) = &self.0 else {
            return None;
        };
        let (dict_end, length) = doubt_at(doubt, at)?.borrowed?;
        let length = ctx.length(length)?;
        let mut reader = Reader::new(repr.data.get().as_ref());
        reader.jump(dict_end);
        let place = DataPlace::read(&mut reader, Some(length))?;
        (!place.is_open && at < place.end).then_some(place.end)
    }

    /// The object whose row, `entry`, doesn't lead to it.
    fn look_elsewhere<'a>(
        &'a self,
        id: ObjectIdentifier,
        entry: EntryType,
        meant: Option<&Meant>,
        ctx: &ReaderContext<'a>,
    ) -> (Found<EntryType>, Option<ReadObject<'a>>) {
        let is_doubted = meant.is_some_and(|meant| meant.is_in_doubt(id.obj_number));
        let (mut found, object) = self.look_in_copies(id, is_doubted, ctx);
        let (Inner::Some(repr), Some(copies)) = (&self.0, self.copies()) else {
            return (found, object);
        };
        let (table, data) = (&repr.table, repr.data.get().as_ref());
        // Whether the object at an offset has its row there, and whether it is a sound one that its
        // row misses.
        let object_at = |at| {
            let header = header_at(data, at)?;
            let own = table.row(meant, header);
            let own = own.filter(|own| !ctx.plain_only() || own.packed().is_none());
            let has_row = own == Some(EntryType::Normal(at));
            let is_missed = |own| self.is_misnumbered(at, header, own);
            Some((has_row, !has_row && own.is_some_and(is_missed)))
        };
        if let Found::Scanned {
            place: EntryType::Normal(offset) | EntryType::StreamCopy(offset, _),
            newer_unread,
        } = &mut found
        {
            let leads_to = match entry {
                EntryType::ObjStream(stream, _) => {
                    table.row(meant, ObjectIdentifier::new(stream, 0))
                }
                entry => Some(entry),
            };
            // Behind the copy may be a newer one with a damaged header.
            if let Some(EntryType::Normal(at)) = leads_to
                && at < data.len()
                && copies.at(id, *offset).is_some_and(|copy| copy.past <= at)
            {
                *newer_unread |= match object_at(at) {
                    Some((_, is_missed)) => is_missed,
                    None => !is_in(&copies.known, at),
                };
            }
        }
        if found.place().is_some() {
            return (found, object);
        }
        let EntryType::Normal(at) = entry else {
            return (Found::Lost(Some(entry)), None);
        };
        if let Some((false, is_missed)) = object_at(at) {
            // The key of an encrypted object depends on its number.
            return match is_missed && repr.decryptor.is_none() {
                true => (Found::Misnumbered(entry), None),
                false => (Found::Lost(Some(entry)), None),
            };
        }
        let leads_nowhere = at == 0 || at >= data.len() || is_in(&copies.whole, at);
        match leads_nowhere && !copies.may_hold(id.obj_number) {
            true => (Found::Nothing, None),
            false => (Found::Lost(Some(entry)), None),
        }
    }

    /// Whether the object at `at` is a sound one, and so is the object `header` that it says it is,
    /// at a row of its own. Many rows can lead to it, so this is worked out once.
    fn is_misnumbered(&self, at: usize, header: ObjectIdentifier, own: EntryType) -> bool {
        let Inner::Some(repr) = &self.0 else {
            return false;
        };
        if let Some(known) = repr.table.misnumbered.get().get(&at) {
            return *known;
        }
        // Whatever these objects refer to doesn't matter.
        let ctx = ReaderContext::dummy();
        let reads = |entry| self.read_at(header, entry, &ctx).is_some();
        let is_misnumbered = reads(own) && reads(EntryType::Normal(at));
        repr.table.misnumbered.get().insert(at, is_misnumbered);
        is_misnumbered
    }

    /// The object at `entry`, `None` if there is no whole one of this number.
    fn read_at<'a>(
        &'a self,
        id: ObjectIdentifier,
        entry: EntryType,
        ctx: &ReaderContext<'a>,
    ) -> Option<ReadObject<'a>> {
        (self.read_torn_too(id, entry, ctx)).filter(|read| !read.is_torn)
    }

    fn read_torn_too<'a>(
        &'a self,
        id: ObjectIdentifier,
        entry: EntryType,
        ctx: &ReaderContext<'a>,
    ) -> Option<ReadObject<'a>> {
        let Inner::Some(repr) = &self.0 else {
            return None;
        };
        let mut ctx = ctx.clone();
        ctx.set_obj_number(id);
        ctx.set_in_content_stream(false);
        ctx.set_in_object_stream(entry.packed().is_some());
        let (value, newer_unread, is_torn) = match entry {
            EntryType::Normal(at) => (value_at(repr.data.get().as_ref(), at, id)?, false, false),
            _ if ctx.plain_only() => return None,
            _ => {
                let (stream, index) = self.member(id, entry)?;
                (stream.value(index)?, stream.newer_unread, stream.is_torn)
            }
        };
        let mut reader = value.clone();
        let object = match entry {
            EntryType::Normal(_) => reader.read_indirect(&ctx)?,
            _ => reader.read_with_context(&ctx)?,
        };
        let read = reader.range(0..reader.offset())?;
        let is_torn = is_torn || matches!(object, Object::Stream(_)) && DataPlace::is_torn(read);
        Some(ReadObject {
            object,
            value,
            end: reader.offset(),
            ctx,
            newer_unread,
            is_torn,
        })
    }

    /// The object stream that `entry` leads into, and the index there, if that is this object.
    fn member(&self, id: ObjectIdentifier, entry: EntryType) -> Option<(&ObjectStream, u32)> {
        let (stream, index) = entry.packed()?;
        if stream == ObjectStreamKey::Number(id.obj_number) {
            return None;
        }
        let stream = self.object_stream(stream)?;
        (stream.obj_number(index) == Some(id.obj_number)).then_some((stream, index))
    }

    fn object_stream(&self, key: ObjectStreamKey) -> Option<&ObjectStream> {
        let Inner::Some(repr) = &self.0 else {
            return None;
        };
        repr.data.object_stream(key, || {
            let id = match key {
                ObjectStreamKey::Number(number) => ObjectIdentifier::new(number, 0),
                ObjectStreamKey::Offset(offset) => header_at(repr.data.get().as_ref(), offset)?,
            };
            let (found, _) = self.look(id, &ReaderContext::of_object_stream(self));
            let (entry, newer_unread) = match (key, found) {
                (ObjectStreamKey::Offset(offset), _) => {
                    let copies = self.copies()?;
                    let copy = copies.at(id, offset);
                    let is_questioned = copy.is_none_or(|copy| copies.is_questioned(copy));
                    (EntryType::Normal(offset), is_questioned)
                }
                (
                    _,
                    Found::Scanned {
                        place,
                        newer_unread,
                    },
                ) => (place, newer_unread),
                _ => (found.place()?, false),
            };
            let is_led_to = id.gen_number == 0 && found.place() == Some(entry);
            Some(ObjectStream {
                number: is_led_to.then_some(id.obj_number),
                newer_unread,
                ..self.unpack(id, entry)?
            })
        })
    }

    fn unpack(&self, id: ObjectIdentifier, entry: EntryType) -> Option<ObjectStream> {
        let read = self.read_torn_too(id, entry, &ReaderContext::of_object_stream(self))?;
        Some(ObjectStream {
            is_torn: read.is_torn,
            ..ObjectStream::new(&read.object.cast()?)?
        })
    }

    #[inline]
    pub(crate) fn needs_decryption(&self, ctx: &ReaderContext<'_>) -> bool {
        match &self.0 {
            Inner::Dummy => false,
            Inner::Some(r) => {
                r.decryptor.is_some() && !ctx.in_content_stream() && !ctx.in_object_stream()
            }
        }
    }

    #[inline]
    pub(crate) fn decrypt(
        &self,
        id: ObjectIdentifier,
        data: &[u8],
        target: DecryptionTarget<'_>,
    ) -> Option<Vec<u8>> {
        match &self.0 {
            Inner::Dummy => Some(data.to_vec()),
            Inner::Some(r) => match &r.decryptor {
                Some(decryptor) => decryptor.decrypt(id, data, target),
                None => Some(data.to_vec()),
            },
        }
    }

    /// Return the object with the given identifier.
    #[allow(private_bounds)]
    pub fn get<'a, T>(&'a self, id: ObjectIdentifier) -> Option<T>
    where
        T: ObjectLike<'a>,
    {
        let ctx = ReaderContext::new(self, false);
        self.get_with(id, &ctx)
    }

    #[allow(private_bounds)]
    pub(crate) fn get_with<'a, T>(
        &'a self,
        id: ObjectIdentifier,
        ctx: &ReaderContext<'a>,
    ) -> Option<T>
    where
        T: ObjectLike<'a>,
    {
        let ReadObject {
            object,
            mut value,
            ctx,
            ..
        } = self.read(id, ctx).1?;
        // The dictionary of a stream, or an object that is only a reference.
        object.cast().or_else(|| value.read_indirect(&ctx))
    }
}

#[derive(Debug, Copy, Clone)]
pub(crate) enum XRefInput<'a> {
    TrailerDictData(&'a [u8]),
    RootRef(ObjectIdentifier),
}

pub(crate) fn find_last_xref_pos(data: &[u8]) -> Option<usize> {
    let needle = b"startxref";
    let pos = findr_needle(data, needle)?;
    let mut finder = Reader::new(data);
    finder.jump(pos);
    finder.forward_tag(needle)?;
    finder.skip_white_spaces_and_comments();
    finder.read_without_context::<i64>()?.try_into().ok()
}

/// What a file has of an object.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Found<Place = ObjectPlace> {
    /// The object that its row in the table leads to.
    Row(Place),
    /// A sound object with another number, as its row leads to that.
    Misnumbered(Place),
    /// The newest copy that can be read, as its row leads elsewhere or the table can't be read.
    Scanned {
        /// Where the copy is.
        place: Place,
        /// Whether a newer copy can't be read, or may be in an object stream that can't be.
        newer_unread: bool,
    },
    /// Null: it has no row, a free one, or one that leads to nothing.
    Nothing,
    /// An object that can't be read, or that may be in an object stream that can't be, and where
    /// it is if that is known.
    Lost(Option<Place>),
}

impl<Place> Found<Place> {
    fn place(self) -> Option<Place> {
        match self {
            Self::Row(place) | Self::Misnumbered(place) | Self::Scanned { place, .. } => {
                Some(place)
            }
            Self::Nothing => None,
            Self::Lost(place) => place,
        }
    }
}

/// Where an object is in the file.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum ObjectPlace {
    /// At this offset.
    Offset(usize),
    /// In the object stream of this number, at this index.
    Packed {
        /// The number of the object stream.
        stream: u32,
        /// The index of the object in it.
        index: u32,
    },
    /// In an object stream whose number a later object took.
    Replaced,
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum EntryType {
    Normal(usize),
    /// The number of an object stream and the index in it, as the table of the file gives them.
    ObjStream(u32, u32),
    /// The offset of one copy of an object stream and the index in it, as a scan found them.
    StreamCopy(usize, u32),
}

impl EntryType {
    /// The object stream that the object is in, and its index there.
    fn packed(self) -> Option<(ObjectStreamKey, u32)> {
        match self {
            Self::Normal(_) => None,
            Self::ObjStream(number, index) => Some((ObjectStreamKey::Number(number), index)),
            Self::StreamCopy(offset, index) => Some((ObjectStreamKey::Offset(offset), index)),
        }
    }
}

type XrefMap = FxHashMap<ObjectIdentifier, EntryType>;

/// The rows of the tables in a file, or of a scan of it. They never change.
#[derive(Debug, Default)]
struct Table {
    rows: XrefMap,
    /// The sections that the rows are from, the newest first.
    sections: Vec<Section>,
    by_scan: bool,
    copies: OnceLock<Copies>,
    newer_misleads: OnceLock<bool>,
    meant: OnceLock<Option<Meant>>,
    /// Whether the object at an offset is a sound one with the wrong number.
    misnumbered: Mutex<FxHashMap<usize, bool>>,
}

impl Table {
    /// The table whose newest section is at `pos`, and its trailer.
    fn read(data: &[u8], pos: usize) -> Result<(&[u8], Self), XRefError> {
        let mut table = Self::default();
        let mut budget = Budget::new(data.len());
        let mut listed = Listed::new(&mut table.rows);
        let trailer = populate_xref_chain(data, pos, &mut listed, &mut budget);
        table.sections = listed.sections;
        match (trailer, budget.work) {
            (Some(trailer), _) => Ok((trailer, table)),
            (None, Some(_)) => Err(XRefError::Unknown),
            (None, None) => Err(XRefError::TooLarge),
        }
    }

    /// Of the copies of each object that can be read, the one that counts most.
    fn of_copies(copies: Copies) -> Self {
        let readable = (copies.sorted.iter()).filter(|copy| copy.readable || copy.is_torn);
        Self {
            rows: readable.map(|copy| (copy.id, copy.entry())).collect(),
            by_scan: true,
            copies: copies.into(),
            ..Self::default()
        }
    }

    /// The row of an object in the rows as they were meant, or else as they are written.
    fn row(&self, meant: Option<&Meant>, id: ObjectIdentifier) -> Option<EntryType> {
        let rows = meant.map_or(&self.rows, |meant| &meant.rows);
        rows.get(&id).copied()
    }

    /// Made of the file alone, as an object that is read here could wait for it.
    fn copies(&self, data: &PdfData, password: &[u8]) -> &Copies {
        self.copies.get_or_init(|| Scan::of(data, password).copies)
    }

    /// The rows as they were meant, if a section misleads that isn't the oldest. A right row in an
    /// older one can be out of date then.
    fn meant_by_newer(&self, data: &[u8]) -> Option<&Meant> {
        let misleads = self.newer_misleads.get_or_init(|| {
            let mut newer = self.sections.iter().rev().skip(1);
            newer.any(|section| section.misleads(data, &self.rows))
        });
        misleads.then(|| self.meant(data))?
    }

    /// The rows as they were meant, if any section misleads.
    fn meant_by_any(&self, data: &[u8]) -> Option<&Meant> {
        self.meant_by_newer(data).or_else(|| {
            let oldest = self.sections.last()?;
            oldest
                .misleads(data, &self.rows)
                .then(|| self.meant(data))?
        })
    }

    fn meant(&self, data: &[u8]) -> Option<&Meant> {
        let read = || {
            let mut meant = Meant::default();
            let mut listed = Listed::new(&mut meant.rows);
            listed.meaning = Some(Meaning {
                data,
                written: &self.rows,
                sections: &self.sections,
                is_misled: false,
                used: vec![],
                free: vec![],
                is_open: false,
            });
            let pos = find_last_xref_pos(data)?;
            populate_xref_chain(data, pos, &mut listed, &mut Budget::new(data.len()))?;
            meant.listed = listed.numbers;
            meant.is_open = listed.meaning?.is_open;
            Some(meant)
        };
        self.meant.get_or_init(read).as_ref()
    }
}

/// The rows of a table with sections that mislead, as they were meant.
#[derive(Debug, Default)]
struct Meant {
    rows: XrefMap,
    /// The numbers with a row, also a free one.
    listed: Numbers,
    /// Whether a row may be meant for another number. Older tables are left out then.
    is_open: bool,
}

impl Meant {
    /// Whether nobody knows if a table lists the object or frees it.
    fn is_in_doubt(&self, number: u32) -> bool {
        self.is_open && !self.listed.contains(number)
    }
}

/// An object that can be read.
struct ReadObject<'a> {
    object: Object<'a>,
    /// Where it was read, and how.
    value: Reader<'a>,
    end: usize,
    ctx: ReaderContext<'a>,
    /// Whether it is in an object stream with a newer copy that can't be read.
    newer_unread: bool,
    /// Whether it is a stream without an end, or in one.
    is_torn: bool,
}

#[derive(Debug, Copy, Clone)]
pub(crate) struct TrailerData {
    pub(crate) pages_ref: ObjectIdentifier,
    pub(crate) root_ref: ObjectIdentifier,
    pub(crate) version: Option<PdfVersion>,
}

impl TrailerData {
    pub(crate) fn dummy() -> Self {
        Self {
            pages_ref: ObjectIdentifier::new(0, 0),
            root_ref: ObjectIdentifier::new(0, 0),
            version: None,
        }
    }
}

#[derive(Debug, Clone)]
struct SomeRepr {
    data: Arc<Data>,
    table: Arc<Table>,
    metadata: Arc<Metadata>,
    decryptor: Option<Arc<Decryptor>>,
    has_ocgs: bool,
    password: Vec<u8>,
    trailer_data: TrailerData,
}

#[derive(Debug, Clone)]
enum Inner {
    Dummy,
    Some(Arc<SomeRepr>),
}

#[derive(Debug)]
struct XRefEntry {
    offset: usize,
    gen_number: i32,
    used: bool,
}

impl XRefEntry {
    pub(crate) fn read(data: &[u8]) -> Option<Self> {
        #[inline(always)]
        fn parse_u32(data: &[u8]) -> Option<u32> {
            let mut accum = 0_u32;

            for byte in data {
                accum = accum.checked_mul(10)?;

                match *byte {
                    b'0'..=b'9' => accum = accum.checked_add((*byte - b'0') as u32)?,
                    _ => return None,
                }
            }

            Some(accum)
        }

        let offset = parse_u32(&data[0..10])? as usize;
        let gen_number = i32::try_from(parse_u32(&data[11..16])?).ok()?;

        let used = match data[17] {
            b'n' => true,
            b'f' => false,
            _ => return None,
        };

        Some(Self {
            offset,
            gen_number,
            used,
        })
    }
}

/// The highest object number that is read in a file of `len` bytes: a table that lists a higher
/// one is [`LoadPdfError::TooLarge`](crate::LoadPdfError::TooLarge).
pub fn highest_object_number(len: usize) -> u32 {
    /// The highest that the specification allows.
    const SPECIFIED: usize = 8_388_607;
    let highest = Budget::objects(len).max(SPECIFIED);
    u32::try_from(highest).unwrap_or(u32::MAX)
}

/// Bounds what reading the tables can cost, far above what a sound file needs.
struct Budget {
    /// Bytes left to read and unpack, `None` once a limit is passed.
    work: Option<u64>,
    /// Bytes that one table may unpack to.
    table: usize,
    objects: usize,
    /// The highest object number.
    number: u32,
}

impl Budget {
    const PER_BYTE: usize = 16;
    /// Clears a table of 100,000 objects that each of 1,000 updates repeats, which costs 1.7 GB
    /// and can be in a file of 3 MB.
    const WORK: u64 = 2 << 30;
    /// The most objects that the specification allows, in the usual rows of 7 bytes and a
    /// predictor.
    const TABLE: usize = 64 << 20;
    /// The same number of objects in rows of 32 bytes.
    const MAX_TABLE: usize = 256 << 20;
    const OBJECTS: usize = 1 << 20;
    /// What a row costs at least, as the time to read one hardly depends on its length.
    const ROW: u64 = 16;

    fn new(len: usize) -> Self {
        let scaled = len.saturating_mul(Self::PER_BYTE);
        Self {
            work: Some(Self::WORK.max(scaled as u64)),
            table: scaled.clamp(Self::TABLE, Self::MAX_TABLE),
            objects: Self::objects(len),
            number: highest_object_number(len),
        }
    }

    fn objects(len: usize) -> usize {
        // Even packed, an object takes more than 3 bytes.
        (len / 3).max(Self::OBJECTS)
    }

    fn take(&mut self, amount: u64) -> Option<()> {
        self.work = self.work?.checked_sub(amount);
        self.work.map(drop)
    }

    fn decode<'a>(&mut self, stream: &Stream<'a>) -> Option<Cow<'a, [u8]>> {
        let mut allowance = self.table;
        match stream.decoded_data_within(&mut allowance) {
            Ok(data) => {
                self.take((self.table - allowance) as u64)?;
                Some(data)
            }
            Err(DecodeFailure::TooLong) => {
                self.work = None;
                None
            }
            Err(_) => None,
        }
    }
}

/// Some of the rows of a section that lead to an object of their own, spread evenly.
#[derive(Debug, Default, Clone)]
struct Section {
    kept: Vec<(ObjectIdentifier, usize)>,
    seen: usize,
    /// How often every second kept row was dropped.
    halved: u32,
    misleads: OnceLock<bool>,
}

impl Section {
    const KEPT: usize = 64;

    fn note(&mut self, id: ObjectIdentifier, offset: usize) {
        if self.seen.is_multiple_of(1 << self.halved) {
            self.kept.push((id, offset));
            if self.kept.len() > Self::KEPT {
                let mut index = 0;
                self.kept.retain(|_| {
                    index += 1;
                    index % 2 == 1
                });
                self.halved += 1;
            }
        }
        self.seen += 1;
    }

    /// Whether more rows lead to a copy of another object that its own row misses than to their own
    /// object, as in a table that is shifted. Other wrong rows say nothing about the numbers.
    fn misleads(&self, data: &[u8], rows: &XrefMap) -> bool {
        *self.misleads.get_or_init(|| {
            let (mut right, mut shifted) = (0, 0);
            for (id, offset) in &self.kept {
                match meant_by(data, rows, *id, *offset) {
                    Some(meant) if meant.obj_number == id.obj_number => right += 1,
                    Some(_) => shifted += 1,
                    None => {}
                }
            }
            shifted > right
        })
    }
}

/// The object that a row was meant for, by the one it leads to. `None` if the row says nothing about
/// the numbers: it leads to no header, or to another object that has its own row as `rows` are
/// written.
fn meant_by(
    data: &[u8],
    rows: &XrefMap,
    id: ObjectIdentifier,
    offset: usize,
) -> Option<ObjectIdentifier> {
    let header = header_at(data, offset)?;
    let is_right = header.obj_number == id.obj_number;
    (is_right || rows.get(&header) != Some(&EntryType::Normal(offset))).then_some(header)
}

/// The header that a row leads to. Whether an object begins there is up to the row.
fn header_at(data: &[u8], offset: usize) -> Option<ObjectIdentifier> {
    // Many rows can lead into one long number.
    const MAX_LEN: usize = 64;
    // In `15 0 obj` is no object 5.
    if offset > 0 && data.get(offset - 1)?.is_ascii_digit() {
        return None;
    }
    let data = data.get(offset..)?;
    Reader::new(&data[..data.len().min(MAX_LEN)]).read_without_context::<ObjectIdentifier>()
}

/// A set of object numbers, with a bit for each.
#[derive(Debug, Default)]
struct Numbers(Vec<u64>);

impl Numbers {
    /// Whether the number was not in the set.
    fn insert(&mut self, number: u32) -> bool {
        let (word, bit) = (number as usize / 64, 1 << (number % 64));
        if word >= self.0.len() {
            self.0.resize(word + 1, 0);
        }
        let is_new = self.0[word] & bit == 0;
        self.0[word] |= bit;
        is_new
    }

    fn remove(&mut self, number: u32) {
        if let Some(word) = self.0.get_mut(number as usize / 64) {
            *word &= !(1 << (number % 64));
        }
    }

    fn contains(&self, number: u32) -> bool {
        (self.0.get(number as usize / 64)).is_some_and(|word| word & (1 << (number % 64)) != 0)
    }
}

/// The objects that the tables list, for tables read from the newest to the oldest.
struct Listed<'a> {
    map: &'a mut XrefMap,
    /// The numbers that have their row.
    numbers: Numbers,
    /// The numbers that rows without an object took, if they are noted.
    freed: Option<Vec<u32>>,
    sections: Vec<Section>,
    /// To read the rows as they were meant.
    meaning: Option<Meaning<'a>>,
}

/// What it takes to tell what the rows of the sections that mislead were meant for.
struct Meaning<'a> {
    data: &'a [u8],
    written: &'a XrefMap,
    sections: &'a [Section],
    /// Whether the section that is read misleads.
    is_misled: bool,
    /// The used rows of the subsection that is read, and the numbers of its free ones.
    used: Vec<(ObjectIdentifier, EntryType)>,
    free: Vec<u32>,
    /// Whether a row may be meant for another number, nobody knows which.
    is_open: bool,
}

impl Meaning<'_> {
    fn meant_by(&self, id: ObjectIdentifier, entry: EntryType) -> Option<ObjectIdentifier> {
        match entry {
            EntryType::Normal(offset) => meant_by(self.data, self.written, id, offset),
            _ => None,
        }
    }

    /// How far most of the rows that say something are off, `None` if they differ.
    fn shift(&self) -> Option<i64> {
        let shift = |(id, entry): &(ObjectIdentifier, EntryType)| {
            let meant = self.meant_by(*id, *entry)?;
            Some(i64::from(meant.obj_number) - i64::from(id.obj_number))
        };
        let mut shifts: Vec<_> = self.used.iter().filter_map(shift).collect();
        // What more than half of them are is also in the middle.
        shifts.sort_unstable();
        let middle = *shifts.get(shifts.len() / 2)?;
        let same = shifts.iter().filter(|shift| **shift == middle).count();
        (same * 2 > shifts.len()).then_some(middle)
    }
}

impl<'a> Listed<'a> {
    fn new(map: &'a mut XrefMap) -> Self {
        Self {
            map,
            numbers: Numbers::default(),
            freed: None,
            sections: vec![],
            meaning: None,
        }
    }

    /// A row that says there is no object of this number, whatever older tables list.
    fn add_none(&mut self, number: u32, budget: &Budget) {
        if let Some(meaning) = &mut self.meaning
            && meaning.is_misled
        {
            meaning.free.push(number);
            return;
        }
        if number <= budget.number
            && self.numbers.insert(number)
            && let Some(freed) = &mut self.freed
        {
            freed.push(number);
        }
    }

    /// Reads a table, then the stream its `XRefStm` names. That holds what the table frees for
    /// readers that don't know xref streams.
    fn add_hybrid(
        &mut self,
        data: &[u8],
        table: usize,
        stream: usize,
        budget: &mut Budget,
    ) -> Option<()> {
        self.freed = Some(vec![]);
        self.add_section(data, table, budget)?;
        let freed = self.freed.take()?;
        for number in &freed {
            self.numbers.remove(*number);
        }
        self.add_section(data, stream, budget)?;
        for number in freed {
            self.numbers.insert(number);
        }
        Some(())
    }

    fn add_section(&mut self, data: &[u8], start: usize, budget: &mut Budget) -> Option<()> {
        if let Some(meaning) = &mut self.meaning {
            let section = meaning.sections.get(self.sections.len())?;
            meaning.is_misled = section.misleads(meaning.data, meaning.written);
        }
        self.sections.push(Section::default());
        let mut reader = Reader::new(data);
        reader.jump(start);
        if is_xref_stream(&reader) {
            populate_from_xref_stream(&mut reader, self, budget)?;
        } else {
            populate_from_xref_table(&mut reader, self, budget)?;
        }
        self.sections.last_mut()?.kept.shrink_to_fit();
        Some(())
    }

    /// Lists an object, unless its number already has a row, whatever the generation.
    fn add(&mut self, id: ObjectIdentifier, entry: EntryType, budget: &mut Budget) -> Option<()> {
        if let Some(meaning) = &mut self.meaning
            && meaning.is_misled
        {
            meaning.used.push((id, entry));
            return Some(());
        }
        if id.obj_number > budget.number {
            budget.work = None;
            return None;
        }

        if let EntryType::Normal(offset) = entry
            && let Some(section) = self.sections.last_mut()
        {
            section.note(id, offset);
        }
        if self.numbers.insert(id.obj_number) {
            self.map.insert(id, entry);
        }
        if self.map.len() > budget.objects {
            budget.work = None;
        }
        budget.work.map(drop)
    }

    /// Lists the rows of a subsection that misleads: one that is off by itself is of the object it
    /// leads to, the others are as far off as most of those. Without such a shift nobody knows what
    /// they are meant for.
    fn end_subsection(&mut self, budget: &mut Budget) -> Option<()> {
        let Some(mut meaning) = self.meaning.take_if(|meaning| meaning.is_misled) else {
            return Some(());
        };
        let shift = meaning.shift();
        let highest = budget.number;
        let moved = |number: u32, shift: Option<i64>| {
            let number = u32::try_from(i64::from(number) + shift?).ok();
            number.filter(|number| *number <= highest)
        };
        for (id, entry) in core::mem::take(&mut meaning.used) {
            let number = id.obj_number;
            let is_packed = entry.packed().is_some();
            if let Some(own) = meaning.meant_by(id, entry) {
                if own.obj_number <= highest {
                    self.add(own, entry, budget)?;
                }
            } else if shift.is_none() {
                // The head of the free rows is no object.
                meaning.is_open |= number != 0;
                if is_packed && number <= highest && !self.numbers.contains(number) {
                    self.add(id, entry, budget)?;
                    self.numbers.remove(number);
                }
            } else if let Some(number) =
                moved(number, shift.map(|by| if is_packed { 0 } else { by }))
            {
                let id = ObjectIdentifier::new(number, id.gen_number);
                self.add(id, entry, budget)?;
            }
        }
        for number in core::mem::take(&mut meaning.free) {
            match moved(number, shift) {
                Some(number) => self.add_none(number, budget),
                None => meaning.is_open |= shift.is_none() && number != 0,
            }
        }
        self.meaning = Some(meaning);
        Some(())
    }
}

fn populate_xref_chain<'a>(
    data: &'a [u8],
    pos: usize,
    listed: &mut Listed<'_>,
    budget: &mut Budget,
) -> Option<&'a [u8]> {
    let mut newest = None;
    let mut chain = BTreeSet::new();
    let mut found = BTreeSet::new();
    let mut sections = vec![];
    let mut next = Some(pos);

    while let Some(pos) = next {
        let start = section_start(data, pos, budget)?;
        if !chain.insert(start) {
            return None;
        }
        let (trailer, is_stream) = read_section(data, start, budget)?;
        newest.get_or_insert(trailer.data());
        let is_new = found.insert(start);

        // In hybrid files, `XRefStm` entries override `Prev` ones. The `Prev` of that stream has
        // no meaning.
        let mut stream = None;
        if !is_stream && let Some(pos) = position(&trailer, XREF_STM)? {
            stream = Some(section_start(data, pos, budget)?).filter(|start| found.insert(*start));
        }
        if is_new {
            sections.push((start, stream));
        } else if let Some(stream) = stream {
            sections.push((stream, None));
        }
        next = position(&trailer, PREV)?;
    }

    for (start, stream) in sections {
        match stream {
            Some(stream) => listed.add_hybrid(data, start, stream, budget)?,
            None => listed.add_section(data, start, budget)?,
        }
        if listed
            .meaning
            .as_ref()
            .is_some_and(|meaning| meaning.is_open)
        {
            break;
        }
    }

    newest
}

/// The position could be before the object number of an xref stream.
fn section_start(data: &[u8], pos: usize, budget: &mut Budget) -> Option<usize> {
    let mut reader = Reader::new(data);
    reader.jump(pos);
    reader.skip_white_spaces_and_comments();
    budget.take((reader.offset() - pos) as u64)?;
    Some(reader.offset())
}

fn is_xref_stream(reader: &Reader<'_>) -> bool {
    let mut reader = reader.clone();
    reader.read_without_context::<ObjectIdentifier>().is_some()
}

fn read_xref_stream<'a>(reader: &mut Reader<'a>) -> Option<Stream<'a>> {
    reader.read_without_context::<ObjectIdentifier>()?;
    reader.skip_white_spaces_and_comments();
    reader.read_indirect(&ReaderContext::dummy())
}

/// The trailer of a section, and whether it is an xref stream.
fn read_section<'a>(data: &'a [u8], start: usize, budget: &mut Budget) -> Option<(Dict<'a>, bool)> {
    let mut reader = Reader::new(data);
    reader.jump(start);
    let is_stream = is_xref_stream(&reader);
    let trailer = if is_stream {
        read_xref_stream(&mut reader)?.dict().clone()
    } else {
        read_xref_table_trailer(&mut reader, &ReaderContext::dummy())?
    };
    budget.take((reader.offset() - start) as u64)?;
    Some((trailer, is_stream))
}

/// The position under `key`, `Some(None)` without one, and `None` if it is not a position.
fn position(trailer: &Dict<'_>, key: &[u8]) -> Option<Option<usize>> {
    match trailer.get::<Object<'_>>(key) {
        Some(Object::Null(_)) => Some(None),
        None if !trailer.contains_key(key) => Some(None),
        _ => Some(Some(trailer.get::<i64>(key)?.try_into().ok()?)),
    }
}

pub(super) struct SubsectionHeader {
    pub(super) start: u32,
    pub(super) num_entries: u32,
}

impl Readable<'_> for SubsectionHeader {
    fn read(r: &mut Reader<'_>, _: &ReaderContext<'_>) -> Option<Self> {
        r.skip_white_spaces();
        let start = r.read_without_context::<u32>()?;
        r.skip_white_spaces();
        let num_entries = r.read_without_context::<u32>()?;
        r.skip_white_spaces();

        Some(Self { start, num_entries })
    }
}

fn populate_from_xref_table(
    reader: &mut Reader<'_>,
    listed: &mut Listed<'_>,
    budget: &mut Budget,
) -> Option<()> {
    reader.forward_tag(b"xref")?;
    reader.skip_white_spaces();

    while let Some(header) = reader.read_without_context::<SubsectionHeader>() {
        reader.skip_white_spaces();

        let start = header.start;
        let end = start.checked_add(header.num_entries)?;

        for obj_number in start..end {
            let bytes = reader.read_bytes(XREF_ENTRY_LEN)?;
            let entry = XRefEntry::read(bytes)?;

            // Entries beyond `Size` are not ignored.
            if entry.used {
                listed.add(
                    ObjectIdentifier::new(obj_number, entry.gen_number),
                    EntryType::Normal(entry.offset),
                    budget,
                )?;
            } else {
                listed.add_none(obj_number, budget);
            }
        }
        listed.end_subsection(budget)?;
    }

    Some(())
}

fn populate_from_xref_stream(
    reader: &mut Reader<'_>,
    listed: &mut Listed<'_>,
    budget: &mut Budget,
) -> Option<()> {
    let stream = read_xref_stream(reader)?;

    let widths = stream.dict().get::<[u8; 3]>(W)?;
    if widths[1] == 0 || widths.iter().any(|width| *width > 8) {
        return None;
    }
    let subsections = xref_stream_index(stream.dict())?;

    let xref_data = budget.decode(&stream)?;
    let mut xref_reader = Reader::new(xref_data.as_ref());
    for (start, num_elements) in subsections {
        xref_stream_subsection(
            &mut xref_reader,
            start,
            num_elements,
            widths,
            listed,
            budget,
        )?;
    }

    Some(())
}

/// The first object number of each subsection and the number of its rows.
fn xref_stream_index(dict: &Dict<'_>) -> Option<Vec<(u32, u32)>> {
    let size = dict.get::<u32>(SIZE)?;
    let index = match dict.get::<Object<'_>>(INDEX) {
        Some(Object::Array(index)) => index,
        Some(Object::Null(_)) => return Some(vec![(0, size)]),
        None if !dict.contains_key(INDEX) => return Some(vec![(0, size)]),
        _ => return None,
    };

    let mut numbers = index.items().map(|(_, item)| match item? {
        MaybeRef::NotRef(number) => u32::try_from(number).ok(),
        MaybeRef::Ref(_) => None,
    });
    let mut subsections = vec![];
    while let Some(start) = numbers.next() {
        subsections.push((start?, numbers.next()??));
    }
    Some(subsections)
}

fn xref_stream_subsection(
    xref_reader: &mut Reader<'_>,
    start: u32,
    num_elements: u32,
    widths: [u8; 3],
    listed: &mut Listed<'_>,
    budget: &mut Budget,
) -> Option<()> {
    let [kind_len, place_len, detail_len] = widths.map(usize::from);
    let row_len = kind_len + place_len + detail_len;
    // Before the budget: a count far beyond the rows is damage, not a table that is too large.
    let rows = xref_reader.read_bytes(row_len.checked_mul(num_elements as usize)?)?;
    let end = start.checked_add(num_elements)?;
    budget.take(Budget::ROW.saturating_sub(row_len as u64) * u64::from(num_elements))?;

    let field = |bytes: &[u8]| {
        bytes
            .iter()
            .fold(0, |num, byte| num << 8 | u64::from(*byte))
    };
    for (obj_number, row) in (start..end).zip(rows.chunks_exact(row_len)) {
        let (kind, row) = row.split_at(kind_len);
        let (place, detail) = row.split_at(place_len);
        let kind = if kind_len == 0 { 1 } else { field(kind) };
        let (place, detail) = (field(place), field(detail));

        let (gen_number, entry) = match kind {
            1 => (
                i32::try_from(detail).ok()?,
                EntryType::Normal(usize::try_from(place).ok()?),
            ),
            2 => (
                0,
                EntryType::ObjStream(u32::try_from(place).ok()?, u32::try_from(detail).ok()?),
            ),
            // Free, or of a type that the specification says to read as null.
            _ => {
                listed.add_none(obj_number, budget);
                continue;
            }
        };
        listed.add(ObjectIdentifier::new(obj_number, gen_number), entry, budget)?;
    }

    listed.end_subsection(budget)
}

fn read_xref_table_trailer<'a>(
    reader: &mut Reader<'a>,
    ctx: &ReaderContext<'a>,
) -> Option<Dict<'a>> {
    reader.skip_white_spaces();
    reader.forward_tag(b"xref")?;
    reader.skip_white_spaces();

    while let Some(header) = reader.read_without_context::<SubsectionHeader>() {
        let len = XREF_ENTRY_LEN.checked_mul(header.num_entries as usize)?;
        reader.jump(reader.offset().checked_add(len)?);
    }

    reader.skip_white_spaces();
    reader.forward_tag(b"trailer")?;
    reader.skip_white_spaces();

    reader.read_with_context::<Dict<'_>>(ctx)
}

fn trailer_of<'a>(data: &'a [u8], xref: &'a XRef) -> Result<Dict<'a>, XRefError> {
    let dict = Reader::new(data).read_with_context(&ReaderContext::new(xref, false));
    dict.ok_or(XRefError::Unknown)
}

fn get_decryptor(trailer_dict: &Dict<'_>, password: &[u8]) -> Result<Option<Decryptor>, XRefError> {
    let Some(encryption_dict) = trailer_dict.get::<Dict<'_>>(ENCRYPT) else {
        return Ok(None);
    };
    let id = trailer_dict
        .get::<Array<'_>>(ID)
        .and_then(|a| a.flex_iter().next::<object::String<'_>>())
        .map(|id| id.to_vec())
        .unwrap_or_default();
    let decryptor = Decryptor::new(&encryption_dict, &id, password);
    decryptor.map(Some).map_err(XRefError::Encryption)
}

pub(crate) struct ObjectStream {
    data: Vec<u8>,
    /// `None` for a copy whose number leads to another.
    number: Option<u32>,
    /// Whether a newer copy of the stream can't be read.
    newer_unread: bool,
    is_torn: bool,
    members: Vec<(u32, Option<Range<usize>>)>,
}

impl ObjectStream {
    pub(crate) fn new(stream: &Stream<'_>) -> Option<Self> {
        let data = stream.decoded_data().ok()?.into_owned();
        let members = Self::read_members(stream, &data)?;

        Some(Self {
            data,
            number: None,
            newer_unread: false,
            is_torn: false,
            members,
        })
    }

    fn read_members(stream: &Stream<'_>, data: &[u8]) -> Option<Vec<(u32, Option<Range<usize>>)>> {
        let num_objects = stream.dict().get::<usize>(N)?;
        let first_offset = stream.dict().get::<usize>(FIRST)?;

        let mut r = Reader::new(data.get(..first_offset)?);
        let mut members = vec![];
        let mut last_start = None;

        for _ in 0..num_objects {
            r.skip_white_spaces_and_comments();
            let obj_num = r.read_without_context::<u32>()?;
            r.skip_white_spaces_and_comments();
            let relative_offset = r.read_without_context::<usize>()?;

            // Offsets must strictly increase, or members could overlap.
            let start = first_offset
                .checked_add(relative_offset)
                .filter(|&start| start < data.len() && last_start.is_none_or(|last| start > last));
            last_start = start.or(last_start);
            members.push((obj_num, start.map(|start| start..data.len())));
        }

        let mut end = data.len();
        for (_, member) in members.iter_mut().rev() {
            if let Some(range) = member.take() {
                let mut r = Reader::new(&data[range.start..end]);
                r.skip_white_spaces_and_comments();
                if !r.at_end() {
                    *member = Some(range.start + r.offset()..end);
                }
                end = range.start;
            }
        }

        Some(members)
    }

    fn obj_number(&self, index: u32) -> Option<u32> {
        Some(self.members.get(index as usize)?.0)
    }

    fn value(&self, index: u32) -> Option<Reader<'_>> {
        let range = self.members.get(index as usize)?.1.clone()?;
        let data = &self.data[range];
        is_value(data, 0).then(|| Reader::new(data))
    }

    fn member_data(&self, index: u32) -> Option<&[u8]> {
        let index = index as usize;
        if let Some((_, next)) = self.members.get(index + 1)
            && may_continue_array(&self.data[next.clone()?])
        {
            return None;
        }
        Some(&self.data[self.members.get(index)?.1.clone()?])
    }
}

/// Whether `data` starts with a reference or closes an array it didn't open.
fn may_continue_array(data: &[u8]) -> bool {
    const MAX_UNCLOSED: usize = 16;

    let mut r = Reader::new(data);
    if r.skip::<ObjRef>(false).is_some() {
        return true;
    }
    let mut depth = 0_usize;
    let mut unclosed = 0_usize;
    loop {
        r.skip_white_spaces_and_comments();
        if r.peek_byte() == Some(b'(') {
            if r.skip::<object::String<'_>>(false).is_some() {
                continue;
            }
            // Trying every later string would be quadratic, so past the limit count each `]` left.
            unclosed += 1;
            if unclosed > MAX_UNCLOSED {
                let rest = r.tail().unwrap_or_default();
                return rest.iter().filter(|&&b| b == b']').count() > depth;
            }
        }
        match r.read_byte() {
            Some(b'[') => depth += 1,
            Some(b']') if depth == 0 => return true,
            Some(b']') => depth -= 1,
            Some(_) => {}
            None => return false,
        }
    }
}

fn parse_metadata(info_dict: &Dict<'_>) -> Metadata {
    Metadata {
        creation_date: info_dict
            .get::<object::String<'_>>(CREATION_DATE)
            .and_then(|c| DateTime::from_bytes(&c)),
        modification_date: info_dict
            .get::<object::String<'_>>(MOD_DATE)
            .and_then(|c| DateTime::from_bytes(&c)),
        title: info_dict
            .get::<object::String<'_>>(TITLE)
            .map(|t| Box::from(t.as_bytes())),
        author: info_dict
            .get::<object::String<'_>>(AUTHOR)
            .map(|t| Box::from(t.as_bytes())),
        subject: info_dict
            .get::<object::String<'_>>(SUBJECT)
            .map(|t| Box::from(t.as_bytes())),
        keywords: info_dict
            .get::<object::String<'_>>(KEYWORDS)
            .map(|t| Box::from(t.as_bytes())),
        creator: info_dict
            .get::<object::String<'_>>(CREATOR)
            .map(|t| Box::from(t.as_bytes())),
        producer: info_dict
            .get::<object::String<'_>>(PRODUCER)
            .map(|t| Box::from(t.as_bytes())),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::collections::BTreeMap;
    use alloc::format;
    use alloc::string::{String, ToString};

    fn object_stream(count: usize, header: &str, body: &str) -> Option<ObjectStream> {
        let first = header.len();
        let len = first + body.len();
        let data = format!(
            "<< /N {count} /First {first} /Length {len} >> stream\n{header}{body}\nendstream"
        );
        let stream = Reader::new(data.as_bytes())
            .read_indirect::<Stream<'_>>(&ReaderContext::dummy())
            .unwrap();
        ObjectStream::new(&stream)
    }

    fn number(stream: &ObjectStream, index: u32) -> Option<u32> {
        stream.value(index)?.read_without_context()
    }

    #[test]
    fn object_stream_header_ends_at_first() {
        assert!(object_stream(2, "1 0 ", "2 4 42").is_none());
    }

    #[test]
    fn object_stream_member_ends_at_next_start() {
        let objects = object_stream(2, "1 0 2 3 ", "(a 42)").unwrap();
        assert!(number(&objects, 0).is_none());
        assert_eq!(number(&objects, 1), Some(42));
    }

    #[test]
    fn object_stream_duplicate_and_empty_slots() {
        let objects = object_stream(4, "1 0 2 0 3 2 4 4 ", "11  42").unwrap();
        assert_eq!(number(&objects, 0), Some(11));
        assert!(number(&objects, 1).is_none());
        assert!(number(&objects, 2).is_none());
        assert_eq!(number(&objects, 3), Some(42));
    }

    #[test]
    fn object_stream_member_data() {
        let unclosed = format!("[1] {}", "(".repeat(1_000_000));
        let many_unclosed = format!("[1] {}2]", "(".repeat(1_000_000));
        for (count, header, body, expected) in [
            (1, "1 0 ", "[1] 2]", Some("[1] 2]")),
            (2, "1 0 2 7 ", "[1] 2] <<>>", Some("[1] 2] ")),
            (2, "1 0 2 0 ", "[1] 2]", None),
            (2, "1 0 2 9 ", "[1] 2]", None),
            (2, "1 0 2 3 ", "[1] 2]", None),
            (2, "1 0 2 3 ", "[1] [2] 3]", None),
            (2, "1 0 2 3 ", "[1] 2 0 R", None),
            (2, "1 0 2 3 ", "[1] << /A --1 >>", Some("[1]")),
            (2, "1 0 2 3 ", "[1] [(]) % ]\n2] endobj", Some("[1]")),
            (2, "1 0 2 3 ", "[1] ( ([) 2]", None),
            (2, "1 0 2 3 ", "[1] ( (%) 2]", None),
            (2, "1 0 2 3 ", "[1] [(2]", Some("[1]")),
            (2, "1 0 2 3 ", "[1] << /A (a ( b) /B [2] >>", Some("[1]")),
            (2, "1 0 2 3 ", "[1] << /A [2] /B (a /C [3] >>", Some("[1]")),
            (2, "1 0 2 3 ", unclosed.as_str(), Some("[1]")),
            (2, "1 0 2 3 ", many_unclosed.as_str(), None),
        ] {
            let objects = object_stream(count, header, body).unwrap();
            assert_eq!(
                objects.member_data(0),
                expected.map(str::as_bytes),
                "{header}{body:.20}"
            );
        }
    }

    fn id(number: u32) -> ObjectIdentifier {
        ObjectIdentifier::new(number, 0)
    }

    fn scan_of(pdf: impl Into<PdfData>) -> XRef {
        fallback(pdf.into(), b"").unwrap()
    }

    #[test]
    fn circular_prev_chain() {
        let mut pdf = b"%PDF-1.0\n1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n".to_vec();
        let expected_xref_pos = pdf.len();
        pdf.extend_from_slice(
            format!(
                "xref\n\
                 0 1\n\
                 0000000000 65535 f \r\n\
                 trailer\n<< /Size 1 /Root 1 0 R /Prev {expected_xref_pos} >>\n\
                 startxref\n{expected_xref_pos}\n%%EOF"
            )
            .as_bytes(),
        );

        let xref_pos = find_last_xref_pos(pdf.as_ref()).unwrap();
        assert!(matches!(
            Table::read(pdf.as_ref(), xref_pos),
            Err(XRefError::Unknown)
        ));
    }

    #[test]
    fn find_last_xref_uses_last_startxref() {
        let pdf = b"%PDF-1.0\nstartxref\n5\n%%EOF\nstartxref\n42\n%%EOF";
        assert_eq!(find_last_xref_pos(pdf), Some(42));
    }

    #[test]
    fn a_scan_keeps_what_the_later_copy_of_an_object_stream_cannot_give() {
        let stream = |dict: &str, header: &str, body: &str| {
            let (first, len) = (header.len(), header.len() + body.len());
            format!("<< {dict} /First {first} /Length {len} >>\nstream\n{header}{body}\nendstream")
        };
        let typed = "/Type /ObjStm /N 2";
        let early = stream(typed, "3 0 4 4 ", "(3a) (4a)");
        // The later copy, what objects 3 and 4 then are, and whether object 9 may be lost.
        let cases = [
            (
                "whole",
                stream(typed, "3 0 4 4 ", "(3b) (4b)"),
                ["3b", "4b"],
                false,
            ),
            (
                "without a type",
                stream("/N 2", "3 0 4 4 ", "(3b) (4b)"),
                ["3b", "4b"],
                false,
            ),
            (
                "without object 4",
                stream("/Type /ObjStm /N 1", "3 0 ", "(3b)"),
                ["3b", "4a"],
                false,
            ),
            (
                "cut short",
                stream(typed, "3 0 4 4 ", "(3b) (4b"),
                ["3b", "4a"],
                false,
            ),
            (
                "cut before object 4",
                stream(typed, "3 0 4 4 ", "(3b)"),
                ["3b", "4a"],
                false,
            ),
            (
                "not a stream",
                "<< /Type /ObjStm /N 2 >>".into(),
                ["3a", "4a"],
                false,
            ),
            ("a number", "7".into(), ["3a", "4a"], false),
            (
                "undecodable",
                stream(
                    "/Type /ObjStm /N 2 /Filter /FlateDecode",
                    "3 0 4 4 ",
                    "(3b) (4b)",
                ),
                ["3a", "4a"],
                true,
            ),
            (
                "with object 9 cut short",
                stream("/Type /ObjStm /N 3", "3 0 4 4 9 8 ", "(3b)(4b)(9b"),
                ["3b", "4b"],
                true,
            ),
        ];
        for (name, later, expected, may_have_lost) in cases {
            let mut pdf = "%PDF-1.7\n".to_string();
            for (number, body) in [
                (1, "<< /Type /Catalog /Pages 2 0 R >>"),
                (2, "<< /Type /Pages /Kids [] /Count 0 >>"),
                (5, &early),
                (5, &later),
                (6, "61"),
            ] {
                pdf.push_str(&format!("{number} 0 obj\n{body}\nendobj\n"));
            }
            pdf.push_str("trailer\n<< /Root 1 0 R >>\n");
            let xref = scan_of(pdf.into_bytes());
            let read = |number| {
                let text = xref.get::<object::String<'_>>(id(number))?;
                Some(core::str::from_utf8(&text).unwrap().to_string())
            };
            assert_eq!(
                [read(3), read(4)],
                expected.map(|t| Some(t.into())),
                "{name}"
            );
            assert_eq!(
                xref.packed_object_data(id(4)),
                Some(format!("({})", expected[1]).as_bytes()),
                "{name}"
            );
            assert_eq!(xref.may_have_lost(id(9)), may_have_lost, "{name}");
            let is_cut = name.starts_with("cut");
            let later = ObjectPlace::Packed {
                stream: 5,
                index: 1,
            };
            let place = match expected[1] {
                "4b" => later,
                _ => ObjectPlace::Replaced,
            };
            let newer_unread = is_cut || name == "undecodable";
            let found = Found::Scanned {
                place,
                newer_unread,
            };
            assert_eq!(xref.find(id(4)), found, "{name}");
            let newest = xref.object_places().map(|places| {
                let four = places.iter().find(|(object, _)| *object == id(4));
                four.unwrap().1
            });
            let expected = match name {
                "undecodable" => None,
                _ if is_cut => Some(later),
                _ => Some(place),
            };
            assert_eq!(newest, expected, "{name}");
        }
    }

    #[test]
    fn a_row_that_leads_to_the_number_of_another_object_counts_if_that_has_its_own() {
        const GOOD: &str = "3@3 0 obj\n31\nendobj\n";
        const WRONG: &str = "4@3 0 obj\n41\nendobj\n";
        const COPY: &str = "4 0 obj\n42\nendobj\n";
        const GLUE: &str = "8 0 obj\n81\nendobj";
        const OPEN: &str = "8 0 obj\n<< /A 81\nendobj\n";
        const PACKED: &str = "5@5 0 obj\n<< /Type /ObjStm /N 1 /First 4 /Length 6 >>\nstream\n\
                              3 0 31\nendstream\nendobj\n";
        const WITH_CATALOG: &str = "5@5 0 obj\n<< /Type /ObjStm /N 2 /First 8 /Length 44 >>\n\
                                    stream\n3 0 1 3 31 << /Type /Catalog /Pages 2 0 R >>\n\
                                    endstream\nendobj\n";
        let counted = PACKED.replace("/N 1", "/N 7 0 R");
        for (name, objects, read) in [
            ("a later header", [CATALOG, GOOD, WRONG, ""], [31, 41]),
            ("an earlier header", [CATALOG, WRONG, GOOD, ""], [31, 41]),
            (
                "object 3 is damaged",
                [CATALOG, "3@3 x obj\n31\nendobj\n", WRONG, ""],
                [41, 0],
            ),
            (
                "object 3 is glued and damaged",
                [CATALOG, GLUE, "3@3 0 obj\n(31\nendobj\n", WRONG],
                [41, 0],
            ),
            (
                "object 4 is elsewhere too",
                [CATALOG, GOOD, WRONG, COPY],
                [31, 42],
            ),
            (
                "a later header, packed",
                [CATALOG, PACKED, WRONG, ""],
                [31, 41],
            ),
            (
                "an earlier header, packed",
                [CATALOG, WRONG, PACKED, ""],
                [31, 41],
            ),
            (
                "packed, object 4 elsewhere",
                [CATALOG, PACKED, WRONG, COPY],
                [31, 42],
            ),
            (
                "the table has object 4 at object 3",
                [
                    CATALOG,
                    "3 0 obj\n41\nendobj\n",
                    "3@4@3 0 obj\n31\nendobj\n",
                    "",
                ],
                [31, 0],
            ),
            ("object 3 is glued", [CATALOG, GLUE, GOOD, WRONG], [31, 41]),
            (
                "object 3 is glued, after the header",
                [CATALOG, WRONG, GLUE, GOOD],
                [31, 41],
            ),
            (
                "object 3 is in an open dictionary",
                [CATALOG, WRONG, OPEN, &format!("{GOOD}>>\n")],
                [31, 41],
            ),
            (
                "the stream is glued",
                [CATALOG, GLUE, PACKED, WRONG],
                [31, 41],
            ),
            (
                "the header is glued",
                [CATALOG, GOOD, GLUE, WRONG],
                [31, 41],
            ),
            (
                "the catalog is packed",
                ["", WITH_CATALOG, "4@1 0 obj\n41\nendobj\n", ""],
                [31, 41],
            ),
            (
                "the count of the stream is glued",
                [
                    CATALOG,
                    &format!("{GLUE}7@7 0 obj\n1\nendobj\n{counted}"),
                    WRONG,
                    "",
                ],
                [31, 41],
            ),
            (
                "the count of the stream is under a wrong header",
                [
                    CATALOG,
                    &format!("{counted}7@7 0 obj\n1\nendobj\n"),
                    "9@7 0 obj\n0\nendobj\n",
                    WRONG,
                ],
                [31, 41],
            ),
        ] {
            let xref = placed(&objects.concat());

            let found = [3, 4].map(|number| xref.get::<u32>(id(number)).unwrap_or(0));
            assert_eq!(found, read, "{name}");
            assert!(xref.get::<Dict<'_>>(id(1)).is_some(), "{name}");
            let kinds = [3, 4].map(|number| match xref.find(id(number)) {
                Found::Row(_) => "row",
                Found::Misnumbered(_) => "misnumbered",
                Found::Scanned { .. } => "scanned",
                Found::Nothing => "nothing",
                Found::Lost(_) => "lost",
            });
            let expected = match name {
                "object 3 is damaged" | "object 3 is glued and damaged" => ["scanned", "lost"],
                "object 4 is elsewhere too" | "packed, object 4 elsewhere" => ["row", "scanned"],
                "the table has object 4 at object 3" => ["row", "nothing"],
                _ => ["row", "misnumbered"],
            };
            assert_eq!(kinds, expected, "{name}");
        }
    }

    const CATALOG: &str = "1@1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n";

    /// `4@` marks where the table has object 4. Objects 1 and 3 are in stream 5 if it has none.
    fn placed(objects: &str) -> XRef {
        let start = "%PDF-1.7\n2@2 0 obj\n<< /Type /Pages /Kids [] /Count 0 >>\nendobj\n";
        let mut pdf = String::new();
        let mut entries = BTreeMap::from([1, 3].map(|number| {
            let index = u32::from(number == 1);
            (number, EntryType::ObjStream(5, index))
        }));
        let marked = [start, objects, "66@ 0 obj\n61\nendobj\n"].concat();
        for part in marked.split_inclusive('@') {
            pdf.push_str(part);
            if pdf.ends_with('@') {
                pdf.pop();
                let number = pdf.pop().and_then(|c| c.to_digit(10)).unwrap();
                entries.insert(number, EntryType::Normal(pdf.len()));
            }
        }
        with_rows(pdf, entries)
    }

    #[test]
    fn an_object_is_parsed_once_however_many_rows_lead_to_it() {
        const ENTRIES: u32 = 4_000;
        let large = format!("[{}]", "1 ".repeat(100_000));
        let plain = format!("3 0 obj\n{large}\nendobj\n");
        let packed = format!(
            "5 0 obj\n<< /Type /ObjStm /N 1 /First 4 /Length {} >>\nstream\n3 0 {large}\n\
             endstream\nendobj\n",
            4 + large.len()
        );
        let hidden = format!("<< /A {plain}>>\n");
        let number = format!("{} 0 obj\n1\nendobj\n", "1".repeat(200_000));
        let small = "3 0 obj\n[1]\nendobj\n";
        for (name, own, wrong) in [
            ("a large wrong object", small, plain.as_str()),
            ("a large object of the table", &plain, small),
            ("a large packed object of the table", &packed, small),
            ("a large object the scan misses", &hidden, small),
            ("a large wrong object the scan misses", small, &hidden),
            ("entries at each digit of a long number", small, &number),
        ] {
            let start = "%PDF-1.7\n1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n\
                         2 0 obj\n<< /Type /Pages /Kids [] /Count 0 >>\nendobj\n";
            let header = |object: &str| object.find("0 obj").unwrap() - 2;
            let own_at = start.len() + header(own);
            let wrong_at = start.len() + own.len() + header(wrong);
            let mut entries = vec![
                (1, EntryType::Normal(9)),
                (3, EntryType::Normal(own_at)),
                (5, EntryType::Normal(own_at)),
            ];
            if own == packed {
                entries[1].1 = EntryType::ObjStream(5, 0);
            }
            let step = usize::from(wrong == number);
            entries.extend((0..ENTRIES).map(|entry| {
                let at = wrong_at - step * entry as usize;
                (6 + entry, EntryType::Normal(at))
            }));
            let xref = with_rows([start, own, wrong].concat(), entries);
            let started = std::time::Instant::now();
            xref.object_places();
            for number in 6..6 + ENTRIES {
                xref.find(id(number));
            }
            assert!(started.elapsed().as_secs() < 5, "{name}");
            let three = xref.get::<Array<'_>>(ObjectIdentifier::new(3, 0)).unwrap();
            assert_eq!(three.raw_iter().count() == 1, own == small, "{name}");
        }
    }

    #[test]
    fn an_object_with_the_header_of_another_is_lost_in_an_encrypted_file() {
        let data = std::fs::read("../tests/pdfs/custom/catalog-in-objstm-aes.pdf").unwrap();
        // The catalog and object 8 are in an object stream.
        for (header, wrong, number, own) in [
            ("\n13 0 obj", "\n11 0 obj", 13, 11),
            ("\n7 0 obj", "\n8 0 obj", 7, 8),
        ] {
            let mut data = data.clone();
            let at = find_needle(&data, header.as_bytes()).unwrap();
            let sound = root_xref(data.clone().into(), b"").unwrap();
            data[at..at + wrong.len()].copy_from_slice(wrong.as_bytes());
            let xref = root_xref(data.into(), b"").unwrap();
            let place = ObjectPlace::Offset(at + 1);
            assert_eq!(xref.look_up(id(number)), (Found::Lost(Some(place)), None));
            assert!(sound.get::<Dict<'_>>(id(own)).is_some());
            assert_eq!(xref.look_up(id(own)), sound.look_up(id(own)));
        }
    }

    const SCAN_HEAD: &str = "1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n\
        2 0 obj\n<< /Type /Pages /Kids [3 0 R] /Count 1 >>\nendobj\n\
        3 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 10 10] >>\nendobj\n";

    fn scanned(objects: &str) -> crate::pdf::Pdf {
        opened(&format!("{objects}trailer\n<< /Size 99 /Root 1 0 R >>\n"))
    }

    fn opened(objects: &str) -> crate::pdf::Pdf {
        crate::pdf::Pdf::new(format!("%PDF-1.7\n{objects}").into_bytes()).unwrap()
    }

    /// What is lost, or older than a copy that can't be read.
    fn lost_of(objects: &str) -> BTreeMap<ObjectIdentifier, Found> {
        let pdf = scanned(objects);
        let found = pdf.xref().copies().unwrap().ids();
        let found = found.map(|id| (id, pdf.xref().find(id)));
        let is_lost = |found: &Found| match found {
            Found::Scanned { newer_unread, .. } => *newer_unread,
            found => matches!(found, Found::Lost(_)),
        };
        found.filter(|(_, found)| is_lost(found)).collect()
    }

    fn packed_copy(number: u32, value: &str) -> String {
        let pairs = format!("{number} 0 ");
        format!(
            "9 0 obj\n<< /Type /ObjStm /N 1 /First {} /Length {} >>\nstream\n{pairs}{value}\n\
             endstream\nendobj\n",
            pairs.len(),
            pairs.len() + value.len()
        )
    }

    #[test]
    fn a_scan_finds_every_header_at_a_line_start_or_glued() {
        let data = b"%PDF-1.7\n1 0 obj\n41\nendobj2 0 obj\n42\nendobj\n%%EOF3 0 obj\n43\nendobj\n\
            x4 0 obj\n44\nendobj\n5 0 obj endobj\n";
        let found: Vec<_> = headers(data).map(|header| header.id.obj_number).collect();
        assert_eq!(found, [1, 2, 3, 5]);
    }

    #[test]
    fn a_walk_drops_the_headers_inside_what_read() {
        let direct = "\n5 0 obj\n67\n";
        let indirect = "\n5 0 obj\n68\n";
        let objects = format!(
            "{SCAN_HEAD}4 0 obj\n(x\n5 0 obj\n66\n)\nendobj\n\
             6 0 obj\n<< /Length {} >>\nstream{direct}endstream\nendobj\n\
             7 0 obj\n<< /Length 8 0 R >>\nstream{indirect}endstream\nendobj\n\
             8 0 obj\n{}\nendobj\n\
             9 0 obj\n<< /Length 3 >>\nstream\n5 0 obj\n69\nendstream\nendobj\n\
             5 0 obj\n55\nendobj\n4 0 obj\n(abc\n10 0 obj\n70\nendobj\n",
            direct.len() - 1,
            indirect.len() - 1
        );
        let data = objects.as_bytes();
        let (copies, ..) = walk(data, &headers(data).collect::<Vec<_>>());
        let kept: Vec<_> = copies
            .iter()
            .map(|copy| (copy.id.obj_number, copy.readable))
            .collect();
        assert_eq!(
            kept,
            [
                (1, true),
                (2, true),
                (3, true),
                (4, true),
                (6, true),
                (7, true),
                (8, true),
                (9, false),
                (5, true),
                (5, true),
                (4, false),
                (10, true),
            ]
        );
    }

    /// The file through its plain copies, those, and the decryptor that the newest trailer names.
    fn walked(data: &[u8]) -> (XRef, Vec<Copy>, Option<Decryptor>) {
        let (copies, _, doubt) = walk(data, &headers(data).collect::<Vec<_>>());
        let xref = XRef::of(
            data.to_vec().into(),
            Table::of_copies(Copies::new(copies.clone(), None)),
            b"",
        );
        let found = trailers(data, &copies, &doubt);
        let newest = trailer_of(found.last().unwrap().dict.data(), &xref).unwrap();
        let decryptor = get_decryptor(&newest, b"").unwrap();
        assert_eq!(newest.contains_key(ENCRYPT), decryptor.is_some());
        (xref, copies, decryptor)
    }

    #[test]
    fn a_scan_makes_the_decryptor_before_the_root() {
        let data = std::fs::read("../tests/pdfs/custom/catalog-in-objstm-aes.pdf").unwrap();
        assert!(walked(&data).2.is_some());

        let plain = format!("{SCAN_HEAD}trailer\n<< /Size 99 /Root 1 0 R >>\n").into_bytes();
        let (_, copies, decryptor) = walked(&plain);
        assert_eq!(trailers(&plain, &copies, &[]).len(), 1);
        assert!(decryptor.is_none());
    }

    #[test]
    fn a_scan_unpacks_an_encrypted_object_stream_with_its_decryptor() {
        let data = std::fs::read("../tests/pdfs/custom/catalog-in-objstm-aes.pdf").unwrap();
        let (xref, copies, decryptor) = walked(&data);
        let streams = copies.iter().filter(|copy| is_object_stream(&data, copy));
        let streams: Vec<_> = streams.copied().collect();
        assert!(!streams.is_empty());
        let unpack = |decryptor| Unpacked::new(&xref, &copies, &streams, decryptor);
        let is_member = |copy: &&Copy| copy.packed.is_some() && copy.readable;

        let unpacked = unpack(decryptor);
        let mut members = unpacked.copies.sorted.iter().filter(is_member);
        assert!(members.any(|member| member.root_marks(&data).has_pages));
        let locked = unpack(None).copies;
        assert_eq!(locked.sorted.iter().filter(is_member).count(), 0);
        assert!(locked.last_unread_stream.is_some());
    }

    #[test]
    fn a_scan_takes_the_newer_of_a_plain_and_a_packed_copy() {
        let plain = "4 0 obj\n41\nendobj\n";
        let packed = packed_copy(4, "42");
        let packed_old = packed_copy(4, "41");
        let plain_new = "4 0 obj\n42\nendobj\n";
        for (name, rest) in [
            ("packed after plain", format!("{plain}{packed}")),
            ("plain after packed", format!("{packed_old}{plain_new}")),
        ] {
            let objects = format!("{SCAN_HEAD}{rest}");
            let pdf = scanned(&objects);
            assert!(pdf.xref().is_rebuilt(), "{name}");
            assert_eq!(
                pdf.xref().get::<u32>(ObjectIdentifier::new(4, 0)),
                Some(42),
                "{name}"
            );
        }
    }

    #[test]
    fn a_scan_opens_the_encrypted_file_with_a_wrong_startxref() {
        let data = std::fs::read("../tests/pdfs/custom/catalog-in-objstm-aes.pdf").unwrap();
        let sound = crate::pdf::Pdf::new(data.clone()).unwrap();
        let found = findr_needle(&data, b"startxref").unwrap() + 9;
        let lead = data[found..]
            .iter()
            .take_while(|b| is_white_space_character(**b))
            .count();
        let at = found + lead;
        let digits = data[at..].iter().take_while(|b| b.is_ascii_digit()).count();
        let value: usize = core::str::from_utf8(&data[at..at + digits])
            .unwrap()
            .parse()
            .unwrap();
        let places = |xref: &XRef| {
            let mut places = xref.object_places().unwrap();
            places.sort_by_key(|(id, _)| *id);
            places
        };
        for damaged_at in [0, value - 40] {
            let mut damaged = data.clone();
            damaged[at..at + digits]
                .copy_from_slice(format!("{damaged_at:0width$}", width = digits).as_bytes());
            let pdf = crate::pdf::Pdf::new(damaged).unwrap();
            assert!(pdf.xref().is_rebuilt());
            assert_eq!(pdf.pages().len(), sound.pages().len());
            assert_eq!(places(pdf.xref()), places(sound.xref()));
        }
    }

    #[test]
    fn a_scan_finds_a_header_glued_to_endobj_and_to_the_eof_mark() {
        let pdf = scanned(
            "1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\
             2 0 obj\n<< /Type /Pages /Kids [3 0 R] /Count 1 >>\nendobj\n%%EOF\
             3 0 obj\n<< /Type /Page /Parent 2 0 R /MediaBox [0 0 10 10] >>\nendobj\n\
             4 0 obj\n44\nendobj\n",
        );
        assert_eq!(pdf.pages().len(), 1);
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(4, 0)), Some(44));
    }

    #[test]
    fn a_scan_does_not_take_a_header_quoted_in_a_string_or_a_stream() {
        let direct = "\n5 0 obj\n67\n";
        let indirect = "\n5 0 obj\n68\n";
        let wrong = "\n5 0 obj\n69\n";
        let objects = format!(
            "{SCAN_HEAD}4 0 obj\n(x\n5 0 obj\n66\n)\nendobj\n\
             6 0 obj\n<< /Length {} >>\nstream{direct}endstream\nendobj\n\
             7 0 obj\n<< /Length 8 0 R >>\nstream{indirect}endstream\nendobj\n\
             8 0 obj\n{}\nendobj\n\
             9 0 obj\n<< /Length 3 >>\nstream{wrong}endstream\nendobj\n\
             5 0 obj\n55\nendobj\n",
            direct.len() - 1,
            indirect.len() - 1
        );
        let pdf = scanned(&objects);
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(5, 0)), Some(55));
        let quoted = pdf
            .xref()
            .get::<object::String<'_>>(ObjectIdentifier::new(4, 0))
            .unwrap();
        assert!(quoted.as_bytes().windows(7).any(|w| w == b"5 0 obj"));
    }

    #[test]
    fn a_scan_survives_a_stream_whose_length_runs_past_the_file() {
        let pdf = scanned(&format!(
            "{SCAN_HEAD}4 0 obj\n<< /Length 999999999 >>\nstream\n5 0 obj\n41\nendstream\n\
             endobj\n5 0 obj\n55\nendobj\n"
        ));
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(5, 0)), Some(55));
    }

    #[test]
    fn a_scan_finds_the_object_after_an_unclosed_string() {
        let pdf = scanned(&format!("{SCAN_HEAD}4 0 obj\n(abc\n5 0 obj\n55\nendobj\n"));
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(5, 0)), Some(55));
    }

    #[test]
    fn a_scan_tells_of_an_object_that_an_unclosed_string_ran_over() {
        let hidden = "5 0 obj\n55\nendobj\n6 0 obj\n(6)\nendobj\n";
        let copy = "5 0 obj\n56\nendobj\n";
        let packed = packed_copy(5, "56");
        let length = hidden.len() + 1;
        for (name, objects, is_lost) in [
            (
                "a string",
                format!("4 0 obj\n(a\nendobj\n{hidden})\nendobj\n"),
                true,
            ),
            (
                "a dictionary",
                format!("4 0 obj\n<< /A (a\nendobj\n{hidden}) >>\nendobj\n"),
                true,
            ),
            (
                "the dictionary of a stream",
                format!("4 0 obj\n<< /A (\n{hidden}) /Length 1 >>\nstream\na\nendstream\nendobj\n"),
                true,
            ),
            (
                "a stream",
                format!("4 0 obj\n<< /Length {length} >>\nstream\n\n{hidden}\nendstream\nendobj\n"),
                false,
            ),
        ] {
            for (before, after) in [("", ""), (copy, ""), (&packed, ""), ("", copy)] {
                let name = format!("{name} between {before:?} and {after:?}");
                let pdf = scanned(&format!("{SCAN_HEAD}{before}{objects}{after}"));
                let (xref, data) = (pdf.xref(), pdf.data().as_ref());
                assert!(xref.get::<Object<'_>>(id(4)).is_some(), "{name}");
                let places = xref.object_places().unwrap();
                let place_of = |number| {
                    let mut places = places.iter().filter(|(listed, _)| *listed == id(number));
                    let place = places.next().map(|(_, place)| *place);
                    assert!(places.next().is_none(), "{name}");
                    place
                };
                let hidden = |text| is_lost.then(|| ObjectPlace::Offset(pdf_find(data, text)));
                let lost = |place: Option<_>| match place {
                    Some(place) => Found::Lost(Some(place)),
                    None => Found::Nothing,
                };

                let six = hidden("6 0 obj");
                assert_eq!(xref.find(id(6)), lost(six), "{name}");
                assert_eq!(place_of(6), six, "{name}");

                let five = hidden("5 0 obj\n55");
                let read = match before == packed {
                    true => Some(ObjectPlace::Packed {
                        stream: 9,
                        index: 0,
                    }),
                    false => find_needle(data, b"5 0 obj\n56").map(ObjectPlace::Offset),
                };
                let is_older = after.is_empty() && five.is_some();
                let expected = read.map_or(lost(five), |place| Found::Scanned {
                    place,
                    newer_unread: is_older,
                });
                assert_eq!(xref.find(id(5)), expected, "{name}");
                assert_eq!(place_of(5), if is_older { five } else { read }, "{name}");
            }
        }
    }

    #[test]
    fn a_scan_and_a_look_up_agree_on_what_reads() {
        for (value, reads) in [
            ("<< /Length 3 >>\nstream\nabc\nendstream", true),
            ("<< /Length 999 >>\nstream\nabc\nendstream", true),
            ("<< /Length 9 0 R >>\nstream\nabc\nendstream", true),
            ("<< /Length 3 >>\nstream abc\nendstream", false),
            ("<< /Length 3 >>\nstream\nabc", false),
            ("<< /Length 999 >>\nstream\nabc", false),
            ("null", true),
            ("7 0 R", true),
            ("[1 ] 2]", true),
            ("[1", false),
            ("", false),
            ("]", false),
            ("6 0 obj\n60", false),
        ] {
            let pdf = scanned(&format!("{SCAN_HEAD}5 0 obj\n{value}\nendobj\n"));
            let (xref, data) = (pdf.xref(), pdf.data().as_ref());
            let entry = EntryType::Normal(pdf_find(data, "5 0 obj"));
            let (_, copies) = xref.copies().unwrap().of(id(5));
            assert_eq!(copies.len(), usize::from(reads), "{value}");
            let read = xref.read_at(id(5), entry, &ReaderContext::new(xref, false));
            assert_eq!(read.is_some(), reads, "{value}");

            let older = "5 0 obj\n50\nendobj\n";
            let pdf = scanned(&format!("{SCAN_HEAD}{older}5 0 obj\n{value}\nendobj\n"));
            let at = pdf_find(pdf.data().as_ref(), older);
            let found = match reads {
                true => copy_at(at + older.len()),
                false => doubted(at),
            };
            assert_eq!(pdf.xref().find(id(5)), found, "{value}");
        }
    }

    #[test]
    fn only_an_object_that_is_not_at_its_row_needs_a_scan() {
        let (mut pdf, mut entries) = start();
        entries.push((5, 1 << 20));
        let newest = put_table(&mut pdf, &entries, "");
        let xref = open_at(pdf, newest);
        let Inner::Some(repr) = &xref.0 else {
            unreachable!()
        };
        for number in [1, 2, 4, 99] {
            xref.look_up(id(number));
            assert!(repr.table.copies.get().is_none(), "{number}");
        }
        xref.look_up(id(5));
        assert!(repr.table.copies.get().is_some());
    }

    #[test]
    fn a_scan_keeps_an_older_copy_when_the_newer_cannot_be_read() {
        let objects = format!("{SCAN_HEAD}4 0 obj\n41\nendobj\n4 0 obj\n<< /A [1 >>\nendobj\n");
        let pdf = scanned(&objects);
        let id = ObjectIdentifier::new(4, 0);
        assert_eq!(pdf.xref().get::<u32>(id), Some(41));
        let first = objects.find("4 0 obj").unwrap() + "%PDF-1.7\n".len();
        let place = ObjectPlace::Offset(first);
        let newer_unread = true;
        assert_eq!(
            pdf.xref().find(id),
            Found::Scanned {
                place,
                newer_unread
            }
        );
    }

    #[test]
    fn an_object_without_a_value_reads_nowhere() {
        for value in ["", "]", "6 0 obj\n60"] {
            let plain = format!("5 0 obj\n{value}\nendobj\n");
            let packed = format!("9 0 obj\n{}\nendobj\n", members(&[(5, value), (8, "80")]));
            for (older, object) in [
                ("", &plain),
                ("", &packed),
                ("5 0 obj\n50\nendobj\n", &plain),
                ("5 0 obj\n50\nendobj\n", &packed),
            ] {
                let name = format!("{object:?} after {older:?}");
                let pdf =
                    format!("%PDF-1.7\n{SCAN_HEAD}{older}{object}trailer\n<< /Root 1 0 R >>\n");
                let at = pdf_find(pdf.as_bytes(), object);
                let mut rows: Vec<_> = (1..=3)
                    .map(|n| (n, pdf_find(pdf.as_bytes(), &format!("{n} 0 obj"))))
                    .map(|(n, at)| (n, EntryType::Normal(at)))
                    .collect();
                let place = match *object == plain {
                    true => {
                        rows.push((5, EntryType::Normal(at)));
                        ObjectPlace::Offset(at)
                    }
                    false => {
                        rows.push((9, EntryType::Normal(at)));
                        rows.push((5, EntryType::ObjStream(9, 0)));
                        ObjectPlace::Packed {
                            stream: 9,
                            index: 0,
                        }
                    }
                };
                let (expected, shown) = match older {
                    "" => (Found::Lost(Some(place)), None),
                    _ => (doubted(pdf_find(pdf.as_bytes(), older)), Some(50)),
                };
                for xref in [
                    scan_of(pdf.clone().into_bytes()),
                    with_rows(pdf.clone(), rows),
                ] {
                    let name = format!("{name}, by a scan: {}", xref.is_rebuilt());
                    assert_eq!(xref.find(id(5)), expected, "{name}");
                    assert_eq!(numbers(&xref, [5]), [shown], "{name}");
                    let places = xref.object_places().unwrap();
                    assert!(places.contains(&(id(5), place)), "{name}");
                    assert!(!xref.is_sound(), "{name}");
                }
            }
        }
    }

    #[test]
    fn a_copy_in_doubt_in_place_of_a_sound_one_that_cannot_be_read_is_lost_too() {
        let unread = "5 0 obj\n378endobj\n";
        let quote = "6 0 obj\n<< /Length 999 >>\nstream\n5 0 obj\n55\nendobj\nendstream\nendobj\n";
        let id = ObjectIdentifier::new(5, 0);
        for objects in [format!("{unread}{quote}"), format!("{quote}{unread}")] {
            let objects = format!("{SCAN_HEAD}{objects}");
            assert_eq!(scanned(&objects).xref().get::<u32>(id), Some(55));
            let at = objects.find(unread).unwrap() + "%PDF-1.7\n".len();
            assert!(lost_of(&objects).contains_key(&id));
            let places = scanned(&objects).xref().object_places().unwrap();
            assert!(places.contains(&(id, ObjectPlace::Offset(at))));
        }
        assert!(!lost_of(&format!("{SCAN_HEAD}{quote}")).contains_key(&id));
    }

    #[test]
    fn a_packed_copy_in_a_stream_without_its_length_is_in_doubt() {
        // Line ends changed on the way garble an object stream, and its numbers with it.
        let plain = "4 0 obj\n41\nendobj\n";
        let whole = packed_copy(4, "42");
        let garbled = whole.replace("/Length 6", "/Length 5");
        assert_ne!(garbled, whole);
        let id = ObjectIdentifier::new(4, 0);
        for (objects, expected, is_lost) in [
            (format!("{plain}{whole}"), 42, false),
            (format!("{plain}{garbled}"), 41, true),
            (format!("{garbled}{plain}"), 41, false),
            (garbled.clone(), 42, false),
        ] {
            let objects = format!("{SCAN_HEAD}{objects}");
            assert_eq!(scanned(&objects).xref().get::<u32>(id), Some(expected));
            assert_eq!(lost_of(&objects).contains_key(&id), is_lost);
        }
    }

    #[test]
    fn a_linearized_file_with_a_lost_table_asks_for_its_password() {
        let mut data =
            std::fs::read("../tests/pdfs/custom/password_encrypted_aes_256.pdf").unwrap();
        data.truncate(findr_needle(&data, b"startxref").unwrap());
        // Such a file ends with the trailer of its second part, which names no root and no key.
        for more in ["", " /Root 900 0 R"] {
            let end = format!("trailer\n<< /Size 9{more} >>\nstartxref\n1\n%%EOF\n");
            let data = [&data[..], end.as_bytes()].concat();
            let open = |password| crate::pdf::Pdf::new_with_password(data.clone(), password);
            for wrong in ["", "wrong"] {
                assert!(matches!(
                    open(wrong),
                    Err(crate::pdf::LoadPdfError::Decryption(
                        DecryptionError::PasswordProtected
                    ))
                ));
            }
            assert_eq!(open("testpw").unwrap().pages().len(), 1);
        }
    }

    #[test]
    fn a_trailer_in_doubt_with_a_key_does_not_refuse_an_unprotected_file() {
        let bogus = "<< /Filter /Standard /V 2 /R 3 /Length 128 /P -4 \
            /O <00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff> \
            /U <ffeeddccbbaa99887766554433221100ffeeddccbbaa99887766554433221100> >>";
        let stream = format!(
            "7 0 obj\n<< /Length 5 >>\nstream\ntrailer\n<< /Encrypt {bogus} /Root 1 0 R \
             /ID [<aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa><bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb>] >>\n\
             endstream\nendobj\n"
        );
        // A trailer outside doubt took no key (the last trailer of a linearized file), so the
        // doubtful key may be another file's: the file asks for no password.
        let rootless = format!("{SCAN_HEAD}{stream}trailer\n<< /Size 9 >>\n");
        assert_eq!(opened(&rootless).pages().len(), 1);
        // A protected file embedded in an open stream, under the same rootless outer trailer.
        let mut enc = std::fs::read("../tests/pdfs/custom/password_encrypted_aes_256.pdf").unwrap();
        enc.truncate(findr_needle(&enc, b"startxref").unwrap());
        let embedded = format!("{SCAN_HEAD}7 0 obj\n<< /Length 5 >>\nstream\n");
        let mut outer = embedded.into_bytes();
        outer.extend_from_slice(&enc);
        outer.extend_from_slice(b"\nendstream\nendobj\ntrailer\n<< /Size 9 >>\n");
        assert_eq!(crate::pdf::Pdf::new(outer).unwrap().pages().len(), 1);
        // With no trailer outside doubt at all, the doubtful key stands: refuse.
        let alone = format!("%PDF-1.7\n{SCAN_HEAD}{stream}");
        assert!(matches!(
            crate::pdf::Pdf::new(alone.into_bytes()),
            Err(crate::pdf::LoadPdfError::Decryption(
                DecryptionError::PasswordProtected
            ))
        ));
    }

    #[test]
    fn a_run_of_dict_starts_is_not_parsed_one_by_one() {
        let objects = format!("{SCAN_HEAD}{}", "<<".repeat(200_000));
        let started = std::time::Instant::now();
        assert_eq!(opened(&objects).pages().len(), 1);
        assert!(started.elapsed().as_secs() < 5);
    }

    #[test]
    fn trailers_with_a_key_that_is_nowhere_do_not_unpack_the_file_again() {
        let count = 2_000;
        let mut objects = format!("{SCAN_HEAD}trailer\n<< /Root 1 0 R >>\n");
        for number in 0..count {
            let packed = packed_copy(8, "1");
            objects += &packed.replacen("9 0 obj", &format!("{} 0 obj", number + 10), 1);
        }
        for number in 0..count {
            objects += &format!(
                "trailer\n<< /Encrypt {} 0 R /Root 7 0 R >>\n",
                number + 90_000
            );
        }
        let started = std::time::Instant::now();
        assert_eq!(opened(&objects).pages().len(), 1);
        assert!(started.elapsed().as_secs() < 5);
    }

    #[test]
    fn trailers_that_take_turns_with_a_key_do_not_unpack_the_file_each_time() {
        let data = std::fs::read("../tests/pdfs/custom/encrypted_rc4_rev2.pdf").unwrap();
        let (_, copies, _) = walked(&data);
        let found = trailers(&data, &copies, &[]);
        let locked = core::str::from_utf8(found.last().unwrap().dict.data()).unwrap();
        let locked = locked.replace("/Root ", "/Root 9");
        let mut more = packed_copy(8, "1").repeat(2_000);
        for _ in 0..2_000 {
            more += &format!("trailer\n{locked}\ntrailer\n<< /Root 900 0 R >>\n");
        }
        let sound = root_xref(data.clone().into(), b"").unwrap();
        let started = std::time::Instant::now();
        let pdf = fallback([&data[..], more.as_bytes()].concat().into(), b"");
        assert_eq!(pdf.unwrap().root_id(), sound.root_id());
        assert!(started.elapsed().as_secs() < 5);
    }

    #[test]
    fn a_filter_does_not_make_an_object_in_an_open_stream_certain() {
        let objects = format!(
            "{SCAN_HEAD}6 0 obj\n<< /Length 999 /Filter /FlateDecode >>\nstream\nJUNKJUNK\n             5 0 obj\n55\nendobj\n7 0 obj\n<< /Length 3 >>\nstream\nabc\nendstream\nendobj\n"
        );
        let pdf = scanned(&objects);
        let id = ObjectIdentifier::new(5, 0);
        assert_eq!(pdf.xref().get::<u32>(id), Some(55));
        assert!(!lost_of(&objects).contains_key(&id));

        let with_older = format!(
            "{SCAN_HEAD}5 0 obj\n50\nendobj\n6 0 obj\n<< /Length 999 /Filter /FlateDecode >>\n             stream\nJUNKJUNK\n5 0 obj\n55\nendobj\n7 0 obj\n<< /Length 3 >>\nstream\nabc\n             endstream\nendobj\n"
        );
        let pdf = scanned(&with_older);
        assert_eq!(pdf.xref().get::<u32>(id), Some(50));
        assert!(lost_of(&with_older).contains_key(&id));
    }

    #[test]
    fn an_open_stream_leaves_the_objects_behind_it_in_doubt() {
        let body = |extra_before: &str, extra_after: &str| {
            format!(
                "{SCAN_HEAD}{extra_before}6 0 obj\n<< /Length 999 >>\nstream\nJUNKJUNK\n                 5 0 obj\n55\nendobj\n7 0 obj\n<< /Length 3 >>\nstream\nabc\nendstream\n                 endobj\n{extra_after}"
            )
        };
        let id = ObjectIdentifier::new(5, 0);
        let alone = scanned(&body("", ""));
        assert_eq!(alone.xref().get::<u32>(id), Some(55));
        assert!(!lost_of(&body("", "")).contains_key(&id));

        let with_older = scanned(&body("5 0 obj\n50\nendobj\n", ""));
        assert_eq!(with_older.xref().get::<u32>(id), Some(50));
        assert!(lost_of(&body("5 0 obj\n50\nendobj\n", "")).contains_key(&id));

        let with_newer = scanned(&body("5 0 obj\n50\nendobj\n", "5 0 obj\n56\nendobj\n"));
        assert_eq!(with_newer.xref().get::<u32>(id), Some(50));
        assert!(lost_of(&body("5 0 obj\n50\nendobj\n", "5 0 obj\n56\nendobj\n")).contains_key(&id));
    }

    #[test]
    fn a_trailer_behind_a_cut_off_stream_counts_if_its_root_is_sound() {
        let pdf = opened(&format!(
            "{SCAN_HEAD}4 0 obj\n<< /Title (Real) >>\nendobj\n6 0 obj\n<< /Length 999 /Filter /FlateDecode >>\nstream\nJUNK\nendobj\ntrailer\n<< /Root 1 0 R /Info 4 0 R >>\n"
        ));
        assert!(pdf.metadata().title.is_some());
    }

    #[test]
    fn a_stream_inside_an_open_stream_keeps_the_doubt() {
        let pdf = scanned(&format!(
            "{SCAN_HEAD}5 0 obj\n50\nendobj\n6 0 obj\n<< /Length 999 >>\nstream\nTEXT\n7 0 obj\n<< /Length 999 /Filter /FlateDecode >>\nstream\nJUNK\n5 0 obj\n55\nendobj\nendstream\nendobj\n"
        ));
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(5, 0)), Some(50));
    }

    #[test]
    fn a_quoted_root_does_not_hide_the_trailer() {
        let pdf = opened(&format!(
            "{SCAN_HEAD}4 0 obj\n<< /Title (Real) >>\nendobj\ntrailer\n<< /Root 1 0 R /Info 4 0 R >>\n6 0 obj\n<< /Length 999 >>\nstream\nTEXT\n1 0 obj\n<< /Quoted true >>\nendobj\nendstream\nendobj\n"
        ));
        assert_eq!(pdf.pages().len(), 1);
        assert!(pdf.metadata().title.is_some());
    }

    #[test]
    fn a_header_in_the_dictionary_of_an_open_stream_is_text() {
        let pdf = scanned(&format!(
            "{SCAN_HEAD}5 0 obj\n50\nendobj\n6 0 obj\n<< /Note (see\n5 0 obj\n55\nendobj\n) /Length 999 /Filter /FlateDecode >>\nstream\nJUNK\nendstream\nendobj\n"
        ));
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(5, 0)), Some(50));
    }

    #[test]
    fn a_quoted_trailer_with_a_quoted_root_comes_after_the_catalog() {
        let pdf = opened(&format!(
            "{SCAN_HEAD}6 0 obj\n<< /Length 999 >>\nstream\nTEXT\n9 0 obj\n<< /Type /Catalog /Pages 10 0 R >>\nendobj\n10 0 obj\n<< /Type /Pages /Kids [] /Count 0 >>\nendobj\n7 0 obj\n<< /Type /XRef /Root 9 0 R /Length 3 >>\nstream\nabc\nendstream\nendobj\n"
        ));
        assert_eq!(pdf.xref().root_id(), ObjectIdentifier::new(1, 0));
    }

    #[test]
    fn an_attached_file_with_streams_of_its_own_stays_in_doubt_to_its_end() {
        let id = ObjectIdentifier::new(5, 0);
        for filter in ["", "/Filter /FlateDecode "] {
            for inner in [3, 999] {
                let objects = format!(
                    "{SCAN_HEAD}5 0 obj\n50\nendobj\n6 0 obj\n<< /Length 999 {filter}>>\nstream\n\
                     7 0 obj\n<< /Length {inner} >>\nstream\nabc\nendstream\nendobj\n\
                     5 0 obj\n99\nendobj\nendstream\nendobj\n8 0 obj\n80\nendobj\n"
                );
                let pdf = scanned(&objects);
                assert_eq!(pdf.xref().get::<u32>(id), Some(50), "{filter}{inner}");
                let lost = lost_of(&objects);
                assert!(lost.contains_key(&id), "{filter}{inner}");
                let behind = format!("{objects}5 0 obj\n51\nendobj\n");
                assert_eq!(
                    scanned(&behind).xref().get::<u32>(id),
                    Some(51),
                    "{filter}{inner}"
                );
                assert!(!lost_of(&behind).contains_key(&id), "{filter}{inner}");
            }
        }
    }

    #[test]
    fn a_confirmed_stream_owns_a_whole_unpacked_pdf() {
        let inner = "1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n            2 0 obj\n<< /Type /Pages /Kids [3 0 R 9 0 R] /Count 2 >>\nendobj\n            9 0 obj\n99\nendobj\n";
        let pdf = scanned(&format!(
            "{SCAN_HEAD}4 0 obj\n<< /Length {} >>\nstream\n{inner}endstream\nendobj\n",
            inner.len()
        ));
        assert_eq!(pdf.pages().len(), 1);
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(9, 0)), None);
    }

    #[test]
    fn a_quoted_catalog_in_doubt_loses_to_the_documents_root() {
        let pdf = scanned(&format!(
            "{SCAN_HEAD}6 0 obj\n<< /Length 999 >>\nstream\nJUNK\n             1 0 obj\n<< /Type /Catalog /Pages 99 0 R >>\nendobj\ntrailer\n             << /Root 1 0 R >>\nendstream\nendobj\n"
        ));
        assert_eq!(pdf.pages().len(), 1);
    }

    #[test]
    fn a_stream_cut_off_before_its_endstream_leaves_the_rest_in_doubt() {
        let objects = format!(
            "{SCAN_HEAD}5 0 obj\n50\nendobj\n7 0 obj\n<< /Length 9999 >>\nstream\n             operators operators\n5 0 obj\n99\nendobj\ncut off here"
        );
        let pdf = scanned(&objects);
        let id = ObjectIdentifier::new(5, 0);
        assert_eq!(pdf.xref().get::<u32>(id), Some(50));
        assert!(lost_of(&objects).contains_key(&id));

        let filtered = format!(
            "{SCAN_HEAD}5 0 obj\n50\nendobj\n7 0 obj\n<< /Length 9999 /Filter /FlateDecode >>\n             stream\ngarbagegarbage\n5 0 obj\n99\nendobj\ncut"
        );
        let pdf = scanned(&filtered);
        assert_eq!(pdf.xref().get::<u32>(id), Some(50));
        assert!(lost_of(&filtered).contains_key(&id));
    }

    #[test]
    fn an_open_stream_hides_no_object_from_a_wrong_row() {
        let sound = "5 0 obj\n55\nendobj\n";
        let newer = "5 0 obj\n56\nendobj\n";
        let damaged = "5 0 obj\n378endobj\n";
        let data = |objects: &str| ("/Length 999", format!("JUNK\n{objects}"));
        let string = format!("/A (a\n{sound}) /Length 999");
        for filter in ["", "/Filter /FlateDecode "] {
            for (name, older, (dict, data), shown, place) in [
                ("alone", None, data(sound), Some((sound, 55)), sound),
                ("older", Some(50), data(sound), None, ""),
                (
                    "two",
                    None,
                    data(&[sound, newer].concat()),
                    Some((newer, 56)),
                    newer,
                ),
                (
                    "damaged",
                    None,
                    data(&[sound, damaged].concat()),
                    Some((sound, 55)),
                    damaged,
                ),
                (
                    "string",
                    None,
                    (string.as_str(), String::new()),
                    None,
                    sound,
                ),
                (
                    "string, older",
                    Some(50),
                    (&string, String::new()),
                    None,
                    sound,
                ),
            ] {
                let name = format!("{name} {filter}");
                let (mut pdf, mut entries) = start();
                let older = older.map(|value| (put(&mut pdf, 5, value).1, value));
                put(
                    &mut pdf,
                    6,
                    format!("<< {dict} {filter}>>\nstream\n{data}endstream"),
                );
                entries.push((5, 1 << 20));
                let newest = put_table(&mut pdf, &entries, "");
                let at = |object: &str| pdf_find(&pdf, object);
                let (place, newest_copy) = match place {
                    "" => (older.unwrap().0, older.unwrap().0),
                    place => (at(shown.map_or(place, |shown| shown.0)), at(place)),
                };
                let (found, value) = match (shown, older) {
                    (_, Some((older, value))) => (doubted(older), Some(value)),
                    (Some((_, value)), None) if place == newest_copy => {
                        (copy_at(place), Some(value))
                    }
                    (Some((_, value)), None) => (doubted(place), Some(value)),
                    (None, None) => (Found::Lost(Some(ObjectPlace::Offset(place))), None),
                };
                let xref = open_at(pdf, newest);
                assert_finds(&xref, &[(5, found)], &name);
                assert_eq!(xref.get::<u32>(id(5)), value, "{name}");
                let newest_copy = (id(5), ObjectPlace::Offset(newest_copy));
                assert!(
                    xref.object_places().unwrap().contains(&newest_copy),
                    "{name}"
                );
            }
        }
    }

    #[test]
    fn a_cut_off_object_stream_may_have_held_any_object() {
        for filter in ["", "/Filter /FlateDecode "] {
            let pdf = format!(
                "%PDF-1.7\n{SCAN_HEAD}trailer\n<< /Root 1 0 R >>\n\
                 9 0 obj\n<< /Type /ObjStm /N 1 /First 4 /Length 999 {filter}>>\nstream\n5 0 5"
            );
            let xref = scan_of(pdf.into_bytes());
            let place = ObjectPlace::Packed {
                stream: 9,
                index: 0,
            };
            let five = match filter {
                "" => Found::Scanned {
                    place,
                    newer_unread: true,
                },
                _ => Found::Lost(None),
            };
            assert_eq!(xref.find(id(5)), five, "{filter}");
            assert_eq!(xref.find(id(6)), Found::Lost(None), "{filter}");
            assert_eq!(xref.object_places(), None, "{filter}");
        }

        let sound = packed_copy(7, "70");
        let image = "6 0 obj\n<< /Length 999 /Filter /DCTDecode >>\nstream\nJUNK\n";
        let pdf = scanned(&format!("{SCAN_HEAD}{image}{sound}"));
        assert_eq!(pdf.xref().find(id(5)), Found::Nothing);
        assert_eq!(pdf.xref().get::<u32>(id(7)), Some(70));
    }

    #[test]
    fn a_header_in_a_string_is_damage_only_if_an_object_could_begin_there() {
        for text in [
            "(see 5 0 obj << >>)",
            "(see\n5 0 obj ]\n)",
            "<< /A (1 5 0 obj 2) >>",
        ] {
            let pdf = scanned(&format!("{SCAN_HEAD}4 0 obj\n{text}\nendobj\n"));
            assert_eq!(pdf.xref().find(id(5)), Found::Nothing, "{text}");

            let older = "5 0 obj\n50\nendobj\n";
            let pdf = scanned(&format!("{SCAN_HEAD}{older}4 0 obj\n{text}\nendobj\n"));
            let at = pdf_find(pdf.data().as_ref(), older);
            assert_eq!(pdf.xref().find(id(5)), copy_at(at), "{text}");
        }
    }

    #[test]
    fn garbage_behind_a_header_between_objects_is_damage() {
        for older in [None, Some("50")] {
            let (mut pdf, mut entries) = start();
            let older = older.map(|older| put(&mut pdf, 5, older).1);
            let damaged = pdf.len();
            pdf.extend(b"5 0 obj ]\nendobj\n");
            entries.push((5, entries[2].1 + 3));
            let newest = put_table(&mut pdf, &entries, "");
            let lost = Found::Lost(Some(ObjectPlace::Offset(damaged)));
            let xref = open_at(pdf, newest);
            assert_finds(&xref, &[(5, older.map_or(lost, doubted))], "garbage");
        }
    }

    #[test]
    fn a_scan_does_not_take_a_header_quoted_in_a_comment() {
        let pdf = scanned(&format!(
            "{SCAN_HEAD}4 0 obj\n<< /A % 5 0 obj\n99 >>\nendobj\n5 0 obj\n55\nendobj\n"
        ));
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(5, 0)), Some(55));
    }

    #[test]
    fn a_scan_does_not_take_a_header_in_a_comment() {
        let pdf = scanned(&format!("{SCAN_HEAD}% 5 0 obj\n5 0 obj\n55\nendobj\n"));
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(5, 0)), Some(55));
    }

    #[test]
    fn a_scan_does_not_take_a_header_as_a_value() {
        let pdf = scanned(&format!("{SCAN_HEAD}4 0 obj 5 0 obj\n55\nendobj\n"));
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(5, 0)), Some(55));
    }

    #[test]
    fn a_scan_does_not_take_a_header_with_a_letter_stuck_to_the_number() {
        let found = headers(b"%PDF-1.7\nx4 0 obj\n44\nendobj\n").count();
        assert_eq!(found, 0);
    }

    fn with_rows(
        pdf: impl Into<Vec<u8>>,
        entries: impl IntoIterator<Item = (u32, EntryType)>,
    ) -> XRef {
        let table = Table {
            rows: entries
                .into_iter()
                .map(|(number, entry)| (id(number), entry))
                .collect(),
            ..Table::default()
        };
        let input = XRefInput::TrailerDictData(b"<< /Root 1 0 R >>");
        XRef::new(pdf.into().into(), table, input, b"").unwrap()
    }

    #[test]
    fn an_object_stream_takes_its_own_values_from_plain_objects() {
        for (key, value, data, needs_it) in [
            ("/N", "1", "7 0 70", true),
            ("/First", "4", "7 0 70", true),
            ("/Filter", "/ASCIIHexDecode", "37203020 3730>", true),
            ("/Length", "6", "7 0 70", false),
        ] {
            for is_packed in [false, true] {
                let name = format!("{key}, packed: {is_packed}");
                let mut pdf = SCAN_HEAD.to_string();
                let mut put = |number: u32, body: &str| {
                    let at = pdf.len();
                    pdf += &format!("{number} 0 obj\n{body}\nendobj\n");
                    (number, EntryType::Normal(at))
                };
                let direct = [("/N", "1"), ("/First", "4"), ("/Length", "6")];
                let direct = direct.iter().filter(|(other, _)| *other != key);
                let direct: String = direct
                    .map(|(key, value)| format!("{key} {value} "))
                    .collect();
                let dict = format!("<< /Type /ObjStm {direct}{key} 8 0 R >>");
                let mut rows = vec![
                    put(6, &format!("{dict}\nstream\n{data}\nendstream")),
                    (7, EntryType::ObjStream(6, 0)),
                ];
                if is_packed {
                    rows.push(put(9, &members(&[(8, value)])));
                    rows.push((8, EntryType::ObjStream(9, 0)));
                } else {
                    rows.push(put(8, value));
                }
                let place = |number: u32| {
                    (
                        number,
                        EntryType::Normal(pdf_find(pdf.as_bytes(), &format!("{number} 0 obj"))),
                    )
                };
                rows.extend([place(1), place(2)]);
                let place = ObjectPlace::Packed {
                    stream: 6,
                    index: 0,
                };
                for value_first in [false, true] {
                    let xref = with_rows(pdf.clone(), rows.clone());
                    if value_first {
                        assert!(xref.get::<Object<'_>>(id(8)).is_some(), "{name}");
                    }
                    let (found, number) = match is_packed && needs_it {
                        true => (Found::Lost(Some(place)), None),
                        false => (Found::Row(place), Some(70)),
                    };
                    assert_eq!(xref.find(id(7)), found, "{name}");
                    assert_eq!(numbers(&xref, [7]), [number], "{name}");
                }
            }
        }
    }

    #[test]
    fn a_long_chain_of_object_streams_does_not_run_out_of_stack() {
        const STREAMS: u32 = 10_000;
        let read = || {
            let mut pdf = SCAN_HEAD.to_string();
            let mut rows = vec![
                (1, EntryType::Normal(0)),
                (2, EntryType::Normal(pdf_find(pdf.as_bytes(), "2 0 obj"))),
            ];
            // Each stream has the count of the one before it.
            let count = |stream: u32| 10 + 2 * stream + 1;
            for stream in 0..STREAMS {
                let number = 10 + 2 * stream;
                rows.push((number, EntryType::Normal(pdf.len())));
                rows.push((count(stream), EntryType::ObjStream(number, 0)));
                let object = members(&[(count(stream) as usize, "1")]);
                let object = match stream + 1 < STREAMS {
                    true => object.replace("/N 1", &format!("/N {} 0 R", count(stream + 1))),
                    false => object,
                };
                pdf += &format!("{number} 0 obj\n{object}\nendobj\n");
            }
            let open = || with_rows(pdf.clone(), rows.clone());
            let (alone, backward) = (open(), open());
            let last = STREAMS - 1;
            assert_eq!(numbers(&backward, [count(last)]), [Some(1)]);
            for stream in (0..last).rev() {
                assert_eq!(numbers(&backward, [count(stream)]), [None], "{stream}");
            }
            let place = ObjectPlace::Packed {
                stream: 10,
                index: 0,
            };
            for xref in [alone, backward] {
                assert_eq!(xref.find(id(count(0))), Found::Lost(Some(place)));
            }
        };
        let thread = std::thread::Builder::new().stack_size(2 << 20);
        thread.spawn(read).unwrap().join().unwrap();
    }

    #[test]
    fn an_object_stream_is_the_same_whatever_object_asks_for_it() {
        let packed = deflated(b"\x025 0 61 ");
        let mut pdf = SCAN_HEAD.as_bytes().to_vec();
        let place = |pdf: &[u8], number| pdf_find(pdf, &format!("{number} 0 obj"));
        let head = [1, 2].map(|number| (number, EntryType::Normal(place(&pdf, number))));
        let stream = EntryType::Normal(pdf.len());
        let dict = "/Type /ObjStm /N 1 /First 4 /Filter /FlateDecode /DecodeParms 8 0 R";
        let len = packed.len();
        pdf.extend(format!("7 0 obj\n<< {dict} /Length {len} >>\nstream\n").bytes());
        pdf.extend(packed);
        pdf.extend(b"\nendstream\nendobj\n");
        // Its length is in the object stream that takes its parameters from it.
        let params = "<< /Length 5 0 R /Predictor 12 /Columns 7 >>\nstream\na\nendstream";
        let (_, params) = put(&mut pdf, 8, params);
        let rows = head.into_iter().chain([
            (5, EntryType::ObjStream(7, 0)),
            (7, stream),
            (8, EntryType::Normal(params)),
        ]);
        for reads_first in [false, true] {
            let xref = with_rows(pdf.clone(), rows.clone());
            if reads_first {
                assert!(xref.get::<Stream<'_>>(id(8)).is_some());
            }
            assert_eq!(numbers(&xref, [5]), [Some(61)], "{reads_first}");
        }
    }

    #[test]
    fn an_object_stream_with_the_header_of_an_object_in_it_is_lost() {
        let (mut pdf, entries) = start();
        let (_, at) = put(&mut pdf, 5, members(&[(5, "50")]));
        let plain = |(number, at)| (number as u32, EntryType::Normal(at));
        let rows = entries.into_iter().map(plain);
        let rows = rows.chain([(5, EntryType::ObjStream(7, 0)), (7, EntryType::Normal(at))]);
        let lost = Found::Lost(Some(ObjectPlace::Offset(at)));
        assert_eq!(with_rows(pdf, rows).find(id(7)), lost);
    }

    #[test]
    fn a_listed_object_that_cannot_be_read_is_lost() {
        let mut pdf = "%PDF-1.7\n".to_string();
        let mut offsets = vec![];
        for object in [
            "1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n",
            "2 0 obj\n<< /Type /Pages /Kids [] /Count 0 >>\nendobj\n",
            "3 0 obj\n<< /Type /ObjStm /N 2 /First 8 /Length 10 >>\nstream\n4 0 5 9 41\nendstream\nendobj\n",
            "6 0 obj\nendobj\n",
            "7 0 obj\n<< /A [1 >>\nendobj\n",
        ] {
            offsets.push(pdf.len());
            pdf.push_str(object);
        }
        pdf.push_str("trailer\n<< /Root 1 0 R >>\n");

        let mut rows = vec![
            (1, EntryType::Normal(offsets[0])),
            (2, EntryType::Normal(offsets[1])),
            (3, EntryType::Normal(offsets[2])),
            (4, EntryType::ObjStream(3, 0)),
            (5, EntryType::ObjStream(3, 1)),
            (6, EntryType::Normal(offsets[3])),
        ];
        let lost = |xref: &XRef| -> Vec<u32> {
            let lost = (1..12).filter(|&number| xref.may_have_lost(id(number)));
            lost.collect()
        };

        let xref = with_rows(pdf.clone(), rows.clone());
        assert_eq!(lost(&xref), [5, 6]);
        assert!(!xref.is_rebuilt());

        // Object 8 is listed but nowhere in the file.
        rows.push((7, EntryType::Normal(offsets[4])));
        rows.push((8, EntryType::Normal(offsets[4])));
        let xref = with_rows(pdf.clone(), rows.clone());
        assert_eq!(lost(&xref), [5, 6, 7, 8]);
        let mut places = xref.object_places().unwrap();
        places.sort_by_key(|(id, _)| *id);
        let packed = |index| ObjectPlace::Packed { stream: 3, index };
        let expected = [
            (id(1), ObjectPlace::Offset(offsets[0])),
            (id(2), ObjectPlace::Offset(offsets[1])),
            (id(3), ObjectPlace::Offset(offsets[2])),
            (id(4), packed(0)),
            (id(5), packed(1)),
            (id(6), ObjectPlace::Offset(offsets[3])),
            (id(7), ObjectPlace::Offset(offsets[4])),
            (id(8), ObjectPlace::Offset(offsets[4])),
        ];
        assert_eq!(places, expected);
        // Without the table, only what the file itself shows.
        let xref = scan_of(pdf.into_bytes());
        assert_eq!(lost(&xref), [5, 6, 7]);
    }

    #[test]
    fn xref_table_trailer_rejects_overflowing_entry_skip() {
        let data = b"xref\n0 999999999999999999999\ntrailer\n<<>>";
        let mut reader = Reader::new(data);
        assert!(read_xref_table_trailer(&mut reader, &ReaderContext::dummy()).is_none());
    }

    #[test]
    fn xref_stream_subsection_rejects_overflowing_object_number() {
        let data = [0, 0, 1, 0];
        let mut budget = Budget::new(0);
        let result = xref_stream_subsection(
            &mut Reader::new(&data),
            u32::MAX,
            2,
            [1, 1, 0],
            &mut Listed::new(&mut XrefMap::default()),
            &mut budget,
        );
        assert!(result.is_none() && budget.work.is_some());
    }

    /// Adds an object and returns its number and place.
    fn put(pdf: &mut Vec<u8>, number: usize, body: impl core::fmt::Display) -> (usize, usize) {
        let at = pdf.len();
        pdf.extend(format!("{number} 0 obj\n{body}\nendobj\n").bytes());
        (number, at)
    }

    fn put_table(pdf: &mut Vec<u8>, entries: &[(usize, usize)], more: &str) -> usize {
        let at = pdf.len();
        let rows = entries
            .iter()
            .map(|(number, at)| format!("{number} 1\n{at:010} 00000 n \n"));
        let rows: String = rows.collect();
        pdf.extend(format!("xref\n{rows}trailer\n<< /Size 10 /Root 1 0 R {more} >>\n").bytes());
        at
    }

    fn put_stream(pdf: &mut Vec<u8>, entries: &[(usize, usize)], more: &str) -> usize {
        let index: String = entries.iter().map(|(n, _)| format!("{n} 1 ")).collect();
        let rows: String = entries
            .iter()
            .map(|(_, at)| format!("01{at:08x}"))
            .collect();
        let len = rows.len() + 1;
        let body = format!(
            "<< /Type /XRef /Size 10 /Root 1 0 R /W [1 4 0] /Index [{index}] \
             /Filter /ASCIIHexDecode /Length {len} {more} >>\nstream\n{rows}>\nendstream"
        );
        put(pdf, 9, body).1
    }

    type Put = fn(&mut Vec<u8>, &[(usize, usize)], &str) -> usize;

    const KINDS: [(&str, Put); 2] = [("tables", put_table), ("streams", put_stream)];

    /// The catalog, the page tree and object 4, which only the oldest table lists.
    fn start() -> (Vec<u8>, Vec<(usize, usize)>) {
        let mut pdf = b"%PDF-1.7\n".to_vec();
        let entries = vec![
            put(&mut pdf, 1, "<< /Type /Catalog /Pages 2 0 R >>"),
            put(&mut pdf, 2, "<< /Type /Pages /Kids [] /Count 0 >>"),
            put(&mut pdf, 4, 40),
        ];
        (pdf, entries)
    }

    fn end(mut pdf: Vec<u8>, newest: usize) -> PdfData {
        pdf.extend(format!("startxref\n{newest}\n%%EOF\n").bytes());
        pdf.into()
    }

    /// `updates` updates that each write object 3 anew, the oldest table with `more`.
    fn updated(updates: usize, put_section: Put, more: &str) -> PdfData {
        let (mut pdf, mut entries) = start();
        let mut more = more.to_string();
        let mut newest = 0;
        for update in 0..=updates {
            entries.push(put(&mut pdf, 3, update));
            newest = put_section(&mut pdf, &entries, &more);
            more = format!("/Prev {newest}");
            entries.clear();
        }
        end(pdf, newest)
    }

    fn numbers<const N: usize>(xref: &XRef, ids: [u32; N]) -> [Option<usize>; N] {
        ids.map(|number| xref.get::<usize>(ObjectIdentifier::new(number, 0)))
    }

    #[test]
    fn every_table_of_a_chain_is_read() {
        for (kind, put_section) in KINDS {
            for updates in [0, 1, 255, 256, 300, 3_000, 20_000] {
                let xref = root_xref(updated(updates, put_section, ""), b"");
                let xref = xref.unwrap_or_else(|why| panic!("{updates} {kind}: {why:?}"));
                assert_eq!(
                    numbers(&xref, [3, 4]),
                    [Some(updates), Some(40)],
                    "{updates} {kind}"
                );
                assert!(!xref.is_rebuilt(), "{updates} {kind}");
            }
        }
    }

    #[test]
    fn a_chain_that_leads_nowhere_is_rebuilt() {
        let newest =
            |put_section| find_last_xref_pos(updated(3, put_section, "").as_ref()).unwrap();
        for (kind, put_section) in KINDS {
            let mores = [
                format!("/Prev {}", newest(put_section)),
                "/Prev 9".into(),
                "/Prev 99999999".into(),
                "/Prev 3000000000".into(),
                "/Prev -9".into(),
                "/Prev 4 0 R".into(),
                "/Prev (9)".into(),
            ];
            for more in mores {
                let pdf = updated(3, put_section, &more);
                let read = root_xref(pdf.clone(), b"");
                assert!(matches!(read, Err(XRefError::Unknown)), "{kind}, {more}");
                let xref = scan_of(pdf);
                assert!(xref.is_rebuilt(), "{kind}, {more}");
                assert_eq!(
                    numbers(&xref, [3, 4]),
                    [Some(3), Some(40)],
                    "{kind}, {more}"
                );
            }
            let xref = root_xref(updated(3, put_section, "/Prev null"), b"").unwrap();
            assert_eq!(numbers(&xref, [3, 4]), [Some(3), Some(40)], "{kind}");
        }
    }

    #[test]
    fn hybrid_files_read_a_table_before_its_stream_and_the_stream_before_older_tables() {
        for (name, shared) in [("a stream for each", false), ("one stream for both", true)] {
            let (mut pdf, mut entries) = start();
            entries.extend([5, 6].map(|n| put(&mut pdf, n, n * 10)));
            let oldest = put_table(&mut pdf, &entries, "");

            let hidden = [5, 6, 7].map(|n| put(&mut pdf, n, n * 10 + 1));
            let stream = put_stream(&mut pdf, &hidden, "");
            let own = [put(&mut pdf, 5, 52)];
            let more = format!("/XRefStm {stream} /Prev {oldest}");
            let older = put_table(&mut pdf, &own, &more);
            // The table frees what its stream holds, for readers that don't know xref streams.
            let at = findr_needle(&pdf, b"trailer").unwrap();
            pdf.splice(at..at, *b"6 2\n0000000000 65535 f \n0000000000 65535 f \n");

            let stream = if shared {
                stream
            } else {
                let hidden = [put(&mut pdf, 8, 83)];
                put_stream(&mut pdf, &hidden, &format!("/Prev {stream}"))
            };
            let own = [put(&mut pdf, 3, 34)];
            let more = format!("/XRefStm {stream} /Prev {older}");
            let newest = put_table(&mut pdf, &own, &more);

            let xref = root_xref(end(pdf, newest), b"").unwrap();
            // A shared stream counts where it is named last, before the older table.
            let five = if shared { 51 } else { 52 };
            let expected = [Some(34), Some(40), Some(five), Some(61), Some(71)];
            assert_eq!(numbers(&xref, [3, 4, 5, 6, 7]), expected, "{name}");
            assert!(!xref.is_rebuilt(), "{name}");
            if !shared {
                assert_eq!(numbers(&xref, [8]), [Some(83)], "{name}");
            }
        }
    }

    #[test]
    fn the_first_row_of_the_newest_table_with_a_number_has_its_object() {
        for (name, tables, expected) in [
            (
                "a higher generation",
                vec![vec![0], vec![1]],
                [None, Some(1)],
            ),
            (
                "a lower generation",
                vec![vec![1], vec![0]],
                [Some(1), None],
            ),
            ("twice in a table", vec![vec![0, 0]], [Some(0), None]),
            ("two in a table", vec![vec![0, 1]], [Some(0), None]),
        ] {
            for is_stream in [false, true] {
                let (mut pdf, entries) = start();
                let mut newest = put_table(&mut pdf, &entries, "");
                let mut copy = 0;
                for generations in &tables {
                    let more = format!("/Prev {newest}");
                    let mut table = String::new();
                    let mut stream = vec![];
                    for generation in generations {
                        let at = pdf.len();
                        pdf.extend(format!("5 {generation} obj\n{copy}\nendobj\n").bytes());
                        copy += 1;
                        table += &format!("5 1\n{at:010} {generation:05} n \n");
                        stream.push(1);
                        stream.extend((at as u32).to_be_bytes());
                        stream.extend((*generation as u16).to_be_bytes());
                    }
                    newest = pdf.len();
                    pdf.extend(if is_stream {
                        let rows =
                            format!("/W [1 4 2] /Index [{}]", "5 1 ".repeat(generations.len()));
                        packed(&rows, "/FlateDecode", &more, &deflated(&stream))
                    } else {
                        format!("xref\n{table}trailer\n<< /Size 10 /Root 1 0 R {more} >>\n").into()
                    });
                }
                let xref = root_xref(end(pdf, newest), b"").unwrap();
                let read = [0, 1]
                    .map(|generation| xref.get::<usize>(ObjectIdentifier::new(5, generation)));
                assert_eq!(read, expected, "{name}, stream: {is_stream}");
                assert_eq!(
                    numbers(&xref, [4]),
                    [Some(40)],
                    "{name}, stream: {is_stream}"
                );
            }
        }
    }

    #[test]
    fn a_row_without_an_object_hides_older_ones() {
        const TABLE: &str = "5 1\n0000000000 00001 f \n";
        for (name, stream, table, expected) in [
            ("a table", None, TABLE, None),
            ("a stream", Some("00 0000 01"), "", None),
            ("an unknown type", Some("03 0000 01"), "", None),
            (
                "a table that hides its stream",
                Some("01 0000 00"),
                TABLE,
                Some(51),
            ),
            ("a table, and its stream", Some("00 0000 01"), TABLE, None),
            (
                "a table twice",
                None,
                "5 2\n0000000000 00001 f \n0000000000 00001 f \n",
                None,
            ),
        ] {
            let (mut pdf, mut entries) = start();
            entries.push(put(&mut pdf, 5, 50));
            let mut newest = put_table(&mut pdf, &entries, "");
            let (_, at) = put(&mut pdf, 5, 51);
            let mut more = format!("/Prev {newest}");
            if let Some(row) = stream {
                let row = row.replace("0000", &format!("{at:04x}"));
                let dict = format!("/W [1 2 1] /Index [5 1] /Filter /ASCIIHexDecode {more}");
                newest = pdf.len();
                pdf.extend(section(&dict, format!("{row}>").as_bytes()));
                more += &format!(" /XRefStm {newest}");
            }
            if !table.is_empty() {
                newest = pdf.len();
                let trailer = format!("trailer\n<< /Size 10 /Root 1 0 R {more} >>\n");
                pdf.extend(format!("xref\n{table}{trailer}").bytes());
            }
            let xref = root_xref(end(pdf, newest), b"").unwrap();
            assert_eq!(numbers(&xref, [4, 5]), [Some(40), expected], "{name}");
            let id = ObjectIdentifier::new(5, 0);
            assert!(!xref.may_have_lost(id) && !xref.is_rebuilt(), "{name}");
        }
    }

    #[test]
    fn a_stream_is_read_with_any_widths_and_index_that_are_sound() {
        let sound = "[5 1]";
        for (widths, index, is_read) in [
            ([0, 2, 0], sound, true),
            ([1, 3, 1], sound, true),
            ([1, 5, 2], sound, true),
            ([1, 6, 2], sound, true),
            ([1, 7, 3], sound, true),
            ([2, 4, 5], sound, true),
            ([8, 8, 8], sound, true),
            ([1, 9, 2], sound, false),
            ([9, 4, 2], sound, false),
            ([1, 4, 9], sound, false),
            ([1, 0, 2], sound, false),
            ([1, 4, 2], "[5 1 6 0]", true),
            ([1, 4, 2], "[6 0 /x 5 1]", false),
            ([1, 4, 2], "[5 1 6]", false),
            ([1, 4, 2], "[5 1 -6 0]", false),
            ([1, 4, 2], "[5 1 (6) 0]", false),
            ([1, 4, 2], "[5 1 ) 6 0]", false),
            ([1, 4, 2], "[5 4 0 R]", false),
            ([1, 4, 2], "[5 4000000000]", false),
            ([1, 4, 2], "5 0 R", false),
            ([1, 4, 2], "(5 1)", false),
        ] {
            let (mut pdf, mut entries) = start();
            entries.push(put(&mut pdf, 5, 50));
            let oldest = put_table(&mut pdf, &entries, "");
            let (_, at) = put(&mut pdf, 5, 51);
            let newest = pdf.len();
            let row = [1, at, 0].into_iter().zip(widths);
            let row = row.flat_map(|(value, width)| {
                (0..width).rev().map(move |byte| {
                    if byte < 8 {
                        (value >> (8 * byte)) as u8
                    } else {
                        0
                    }
                })
            });
            let widths = widths.map(|width: usize| width.to_string()).join(" ");
            let dict = format!("/W [{widths}] /Index {index} /Prev {oldest}");
            pdf.extend(section(&dict, &row.collect::<Vec<_>>()));
            let read = root_xref(end(pdf, newest), b"");
            if is_read {
                assert_eq!(
                    numbers(&read.unwrap(), [4, 5]),
                    [Some(40), Some(51)],
                    "{dict}"
                );
            } else {
                assert!(matches!(read, Err(XRefError::Unknown)), "{dict}");
            }
        }
    }

    /// An xref stream with the number 9.
    fn section(dict: &str, rows: &[u8]) -> Vec<u8> {
        let len = rows.len();
        let head = format!("9 0 obj\n<< /Type /XRef /Size 10 /Root 1 0 R {dict} /Length {len} >>");
        [
            head.as_bytes(),
            b"\nstream\n",
            rows,
            b"\nendstream\nendobj\n",
        ]
        .concat()
    }

    #[test]
    fn a_small_file_can_have_any_object_number_that_the_specification_allows() {
        let highest = highest_object_number(0);
        assert_eq!(highest, 8_388_607);
        for number in [2_000_000, highest, highest + 1] {
            let (mut pdf, mut entries) = start();
            entries.push(put(&mut pdf, number as usize, 50));
            let newest = put_table(&mut pdf, &entries, "");
            let read = root_xref(end(pdf, newest), b"");
            if number > highest {
                assert!(matches!(read, Err(XRefError::TooLarge)), "{number}");
            } else {
                assert_eq!(numbers(&read.unwrap(), [number]), [Some(50)]);
            }
        }
    }

    #[test]
    fn a_stream_that_is_both_named_by_a_table_and_before_it_is_read_once() {
        let (mut pdf, mut entries) = start();
        entries.push(put(&mut pdf, 5, 50));
        let oldest = put_table(&mut pdf, &entries, "");
        let hidden = [put(&mut pdf, 5, 51)];
        let stream = put_stream(&mut pdf, &hidden, &format!("/Prev {oldest}"));
        let own = [put(&mut pdf, 3, 30)];
        let more = format!("/XRefStm {stream} /Prev {stream}");
        let newest = put_table(&mut pdf, &own, &more);
        let xref = root_xref(end(pdf, newest), b"").unwrap();
        assert_eq!(numbers(&xref, [3, 4, 5]), [Some(30), Some(40), Some(51)]);
        assert!(!xref.is_rebuilt());
    }

    /// A stream with `data` packed, and `filter` as its filters.
    fn packed(rows: &str, filter: &str, more: &str, data: &[u8]) -> Vec<u8> {
        let head = format!(
            "<< /Type /XRef /Size 10 /Root 1 0 R {rows} /Filter {filter} \
             /Length {} {more} >>\nstream\n",
            data.len()
        );
        [
            b"9 0 obj\n",
            head.as_bytes(),
            data,
            b"\nendstream\nendobj\n",
        ]
        .concat()
    }

    fn deflated(data: &[u8]) -> Vec<u8> {
        miniz_oxide::deflate::compress_to_vec_zlib(data, 6)
    }

    #[test]
    fn a_table_that_every_update_repeats_is_read() {
        let (objects, updates) = (100_000, 1_000);
        let (mut pdf, entries) = start();
        let mut rows = vec![0; objects * 7];
        for (number, at) in entries {
            rows[number * 7] = 1;
            rows[number * 7 + 1..][..4].copy_from_slice(&(at as u32).to_be_bytes());
        }
        for (number, row) in rows.as_chunks_mut::<7>().0.iter_mut().enumerate().skip(10) {
            row[0] = 2;
            row[1..5].copy_from_slice(&9_u32.to_be_bytes());
            row[5..].copy_from_slice(&(number as u16).to_be_bytes());
        }
        let data = deflated(&rows);
        let mut newest = 0;
        for update in 0..=updates {
            let more = if update == 0 {
                String::new()
            } else {
                format!("/Prev {newest}")
            };
            newest = pdf.len();
            pdf.extend(packed(
                &format!("/W [1 4 2] /Index [0 {objects}]"),
                "/FlateDecode",
                &more,
                &data,
            ));
        }
        let xref = root_xref(end(pdf, newest), b"").unwrap();
        assert_eq!(numbers(&xref, [4]), [Some(40)]);
        assert!(!xref.is_rebuilt());
    }

    #[test]
    fn the_most_objects_that_a_file_can_have_are_read() {
        let objects = 8_388_607;
        let (mut pdf, entries) = start();
        let mut rows = [2, 0, 0, 0, 9, 0, 0].repeat(objects);
        for (number, at) in entries {
            rows[number * 7] = 1;
            rows[number * 7 + 1..][..4].copy_from_slice(&(at as u32).to_be_bytes());
        }
        // For the objects themselves, which take more than 3 bytes each.
        pdf.resize(pdf.len() + objects * 3, b' ');
        let newest = pdf.len();
        let listed = format!("/W [1 4 2] /Index [0 {objects}]");
        pdf.extend(packed(&listed, "/FlateDecode", "", &deflated(&rows)));
        let xref = root_xref(end(pdf, newest), b"").unwrap();
        assert_eq!(xref.len(), objects);
        assert_eq!(numbers(&xref, [4]), [Some(40)]);
        assert!(!xref.is_rebuilt());
    }

    #[test]
    fn a_section_misleads_if_more_of_its_rows_are_shifted_than_right() {
        // Where the rows of object 10 and up lead: right, to an object that has no row there, to one
        // that has, to no header or past the end.
        for (name, right, wrong, misleads) in [
            ("no rows", 0, [0; 4], false),
            ("as many", 3, [3, 0, 0, 0], false),
            ("more", 3, [4, 0, 0, 0], true),
            ("more, among others", 3, [4, 9, 9, 9], true),
            ("one of many", 5_000, [1, 0, 0, 0], false),
            ("few right ones", 100, [5_000, 0, 0, 0], true),
            ("at objects with rows", 1, [0, 100, 0, 0], false),
            ("no headers", 1, [0, 0, 100, 0], false),
            ("past the end", 1, [0, 0, 0, 100], false),
        ] {
            for (kind, put_section) in KINDS {
                let (mut pdf, entries) = start();
                let oldest = put_table(&mut pdf, &entries, "");
                let (_, unlisted) = put(&mut pdf, 8, 80);
                let places = [unlisted, entries[2].1, 0, pdf.len() + (1 << 20)];
                let mut rows: Vec<_> = (10..10 + right)
                    .map(|number| put(&mut pdf, number, 1))
                    .collect();
                for (count, at) in wrong.into_iter().zip(places) {
                    rows.extend((0..count).map(|_| (0, at)));
                }
                for (row, number) in rows.iter_mut().zip(10..) {
                    row.0 = number;
                }
                let newest = put_section(&mut pdf, &rows, &format!("/Prev {oldest}"));
                let xref = root_xref(end(pdf, newest), b"").unwrap();
                assert_eq!(misleading(&xref), [misleads, false], "{name}, {kind}");
            }
        }
    }

    fn misleading(xref: &XRef) -> Vec<bool> {
        let Inner::Some(repr) = &xref.0 else {
            return vec![];
        };
        let table = &repr.table;
        let misleads = |section: &Section| section.misleads(repr.data.get().as_ref(), &table.rows);
        table.sections.iter().map(misleads).collect()
    }

    #[test]
    fn a_section_with_packed_rows_only_does_not_mislead() {
        let (mut pdf, entries) = start();
        let oldest = put_table(&mut pdf, &entries, "");
        let newest = pdf.len();
        let dict = format!("/W [1 1 1] /Index [5 2] /Prev {oldest}");
        pdf.extend(section(&dict, &[2, 7, 0, 2, 7, 1]));
        let xref = root_xref(end(pdf, newest), b"").unwrap();
        assert_eq!(misleading(&xref), [false, false]);
    }

    #[test]
    fn the_kept_rows_of_a_section_are_spread_over_it() {
        for rows in [1, 64, 65, 66, 1_000, 22_000_000] {
            let mut section = Section::default();
            for row in 0..rows {
                section.note(ObjectIdentifier::new(1, 0), row);
            }
            let kept: Vec<_> = section.kept.iter().map(|(_, row)| *row).collect();
            assert!(kept.len() <= 64 && kept.len() >= rows.min(33), "{rows}");
            let step = kept.get(1).copied().unwrap_or(1);
            assert!(
                kept.iter()
                    .enumerate()
                    .all(|(index, row)| *row == index * step),
                "{rows}"
            );
            assert!(kept.last().unwrap() + step >= rows, "{rows}");
        }
    }

    #[test]
    fn a_small_file_with_tables_beyond_all_bounds_is_not_read() {
        let zeros = |len| deflated(&vec![0; len]);
        let chain = |data: &[u8], filter: &str, rows: &str, streams: usize| {
            let (mut pdf, _) = start();
            let mut more = String::new();
            let mut newest = 0;
            for _ in 0..streams {
                newest = pdf.len();
                pdf.extend(packed(rows, filter, &more, data));
                more = format!("/Prev {newest}");
            }
            end(pdf, newest)
        };

        let one = "/W [1 4 2] /Index [0 1]";
        let huge = zeros(Budget::TABLE + 1);
        let twice = "[/FlateDecode /FlateDecode]";
        for (name, pdf) in [
            ("one table", chain(&huge, "/FlateDecode", one, 1)),
            ("packed twice", chain(&deflated(&huge), twice, one, 1)),
            ("more objects than fit in the file", {
                let (mut pdf, _) = start();
                pdf.resize(4 << 20, b' ');
                let newest = pdf.len();
                let listed = deflated(&[1; 7].repeat(1_500_000));
                let rows = "/W [1 4 2] /Index [0 1500000]";
                pdf.extend(packed(rows, "/FlateDecode", "", &listed));
                end(pdf, newest)
            }),
        ] {
            let read = root_xref(pdf, b"");
            assert!(matches!(read, Err(XRefError::TooLarge)), "{name}");
        }

        let nested = {
            let (mut pdf, _) = start();
            let first = pdf.len();
            let head = |at: usize| {
                format!(
                    "9 0 obj\n<< /Type /XRef /Size 10 /Root 1 0 R /W [1 4 0] /Index [1 1] \
                     /Prev {at:010} >>\nstream\n\x01\x00\x00\x00\x09"
                )
            };
            for level in 1..=200 {
                pdf.extend(head(first + level * head(0).len()).bytes());
            }
            pdf.extend(b"\nendstream\nendobj\n");
            end(pdf, first)
        };
        let listed = deflated(&[1; 7].repeat(10_000));
        for (name, pdf) in [
            (
                "many tables",
                chain(&zeros(100_000), "/FlateDecode", one, 20),
            ),
            (
                "many objects",
                chain(&listed, "/FlateDecode", "/W [1 4 2] /Index [1 10000]", 1),
            ),
            (
                "short rows",
                chain(
                    &zeros(70_000),
                    "/FlateDecode",
                    &format!("/W [0 1 0] /Index [{}]", "0 500 ".repeat(140)),
                    1,
                ),
            ),
            ("tables in tables", nested),
        ] {
            let pos = find_last_xref_pos(pdf.as_ref()).unwrap();
            let mut budget = Budget {
                work: Some(1 << 20),
                table: 1 << 20,
                objects: 1_000,
                number: highest_object_number(0),
            };
            let mut rows = XrefMap::default();
            let mut listed = Listed::new(&mut rows);
            let read = populate_xref_chain(pdf.as_ref(), pos, &mut listed, &mut budget);
            assert!(read.is_none() && budget.work.is_none(), "{name}");
        }
    }

    fn copy_at(offset: usize) -> Found {
        Found::Scanned {
            place: ObjectPlace::Offset(offset),
            newer_unread: false,
        }
    }

    fn doubted(offset: usize) -> Found {
        Found::Scanned {
            place: ObjectPlace::Offset(offset),
            newer_unread: true,
        }
    }

    fn row(offset: usize) -> Found {
        Found::Row(ObjectPlace::Offset(offset))
    }

    fn open_at(pdf: Vec<u8>, newest: usize) -> XRef {
        root_xref(end(pdf, newest), b"").unwrap()
    }

    /// An object stream with these objects.
    fn members(objects: &[(usize, &str)]) -> String {
        let mut header = String::new();
        let mut body = String::new();
        for (number, object) in objects {
            header += &format!("{number} {} ", body.len());
            body += &format!("{object} ");
        }
        format!(
            "<< /Type /ObjStm /N {} /First {} /Length {} >>\nstream\n{header}{body}\nendstream",
            objects.len(),
            header.len(),
            header.len() + body.len()
        )
    }

    const UNREAD: &str = "<< /Type /ObjStm /N 1 /First 4 /Length 3 /Filter /FlateDecode >>\n\
                          stream\nabc\nendstream";

    #[test]
    fn an_answer_does_not_depend_on_what_was_read_before() {
        for name in [
            "custom/font_standard_widths_array.pdf",
            "custom/lopdf_issue_449_2.pdf",
            "custom/object_stream_wrong_index.pdf",
            "custom/xref_invalid_offsets.pdf",
            "load/concurrent_xref_repair.pdf",
            "load/issue83.pdf",
            "load/issue356.pdf",
            "load/issue357.pdf",
            "load/issue391.pdf",
        ] {
            let data = PdfData::from(std::fs::read(format!("../tests/pdfs/{name}")).unwrap());
            let open = || root_xref(data.clone(), b"").unwrap_or_else(|_| scan_of(data.clone()));
            let [first, forward, backward] = [(); 3].map(|()| open());
            let mut places = first.object_places().unwrap();
            places.sort_by_key(|(id, place)| match place {
                ObjectPlace::Offset(offset) => (*offset, id.obj_number),
                _ => (usize::MAX, id.obj_number),
            });
            let ids: Vec<_> = places.iter().map(|(id, _)| *id).collect();
            for id in &ids {
                forward.get::<Object<'_>>(*id);
            }
            for id in ids.iter().rev() {
                backward.get::<Object<'_>>(*id);
            }
            let highest = ids.iter().map(|id| id.obj_number).max().unwrap();
            for id in ids.into_iter().chain([id(highest + 1)]) {
                let alone = open();
                let expected = alone.look_up(id);
                let listed = places.iter().filter(|(listed, _)| *listed == id);
                let listed: Vec<_> = listed.map(|(_, place)| *place).collect();
                match expected.0 {
                    Found::Scanned {
                        newer_unread: true, ..
                    } => assert_eq!(listed.len(), 1, "{name}, {id:?}"),
                    found => assert!(found.place().into_iter().eq(listed), "{name}, {id:?}"),
                }
                for (order, xref) in [
                    ("alone", &alone),
                    ("forward", &forward),
                    ("backward", &backward),
                ] {
                    assert!(xref.look_up(id) == expected, "{name}, {id:?}, {order}");
                    assert!(
                        xref.get::<Object<'_>>(id) == expected.1,
                        "{name}, {id:?}, {order}"
                    );
                }
            }
        }
    }

    #[test]
    fn one_wrong_row_leaves_every_other_object_at_its_own_row() {
        let (mut pdf, mut entries) = start();
        entries.push(put(&mut pdf, 5, 50));
        entries.push(put(&mut pdf, 6, members(&[(7, "70"), (8, "80")])));
        let four = entries[2].1;
        entries[2].1 = entries[3].1 + 3;
        let stream = pdf.len();
        pdf.extend(section(
            "/W [1 2 1] /Index [7 2]",
            &[2, 0, 6, 0, 2, 0, 6, 1],
        ));
        // A copy that no table lists.
        put(&mut pdf, 5, 51);
        let table = put_table(&mut pdf, &entries, &format!("/Prev {stream}"));
        let xref = open_at(pdf, table);

        for _ in 0..2 {
            for (number, at) in &entries {
                if *number != 4 {
                    assert_eq!(xref.find(id(*number as u32)), row(*at), "{number}");
                }
            }
            for index in [0, 1] {
                let place = ObjectPlace::Packed { stream: 6, index };
                assert_eq!(xref.find(id(7 + index)), Found::Row(place));
            }
            assert_eq!(
                numbers(&xref, [4, 5, 7, 8]),
                [Some(40), Some(50), Some(70), Some(80)]
            );
            assert_eq!(xref.find(id(4)), copy_at(four));
            assert!(!xref.is_rebuilt() && !xref.is_sound());
        }
    }

    #[test]
    fn a_wrong_row_changes_the_place_of_its_own_object_only() {
        let (mut pdf, _) = start();
        let packed = |first| members(&[(7, first), (8, "80")]);
        let mut rows = [
            put(&mut pdf, 3, "[1]"),
            put(&mut pdf, 5, packed("70")),
            put(&mut pdf, 6, 60),
        ];
        // Copies that no table lists.
        put(&mut pdf, 3, "[2]");
        put(&mut pdf, 5, packed("71"));
        let six = rows[2].1;
        rows[2].1 += 1;
        let mut entries: Vec<_> = rows
            .iter()
            .map(|(number, at)| (*number as u32, EntryType::Normal(*at)))
            .collect();
        entries.extend([1, 2].map(|number| {
            let at = pdf_find(&pdf, &format!("{number} 0 obj"));
            (number, EntryType::Normal(at))
        }));
        entries.extend([(7, 0), (8, 1)].map(|(n, index)| (n, EntryType::ObjStream(5, index))));
        // Object 9 has no member there: index 0 is object 7.
        entries.push((9, EntryType::ObjStream(5, 0)));
        let xref = with_rows(pdf, entries);

        assert_eq!(xref.find(id(6)), copy_at(six));
        let packed = |index| ObjectPlace::Packed { stream: 5, index };
        let places = xref.object_places().unwrap();
        for (number, place) in [
            (3, ObjectPlace::Offset(rows[0].1)),
            (5, ObjectPlace::Offset(rows[1].1)),
            (6, ObjectPlace::Offset(six)),
            (7, packed(0)),
            (8, packed(1)),
        ] {
            if number != 6 {
                assert_eq!(xref.find(id(number)), Found::Row(place), "{number}");
            }
            assert!(places.contains(&(id(number), place)), "{number}");
        }
        assert_eq!(numbers(&xref, [6, 7, 8]), [Some(60), Some(70), Some(80)]);
        assert_eq!(xref.packed_object_data(id(7)), Some(&b"70 "[..]));
        assert_eq!(
            xref.find(id(9)),
            Found::Lost(Some(ObjectPlace::Packed {
                stream: 5,
                index: 0
            }))
        );
        assert_eq!(numbers(&xref, [9]), [None]);
    }

    #[test]
    fn an_object_that_no_row_lists_is_nothing_whatever_was_read() {
        let (mut pdf, mut entries) = start();
        entries.extend([5, 6, 7].map(|number| put(&mut pdf, number, number)));
        entries[3].1 += 3;
        // No table lists object 8.
        put(&mut pdf, 8, 80);
        let oldest = put_table(&mut pdf, &entries, "");
        let own = [put(&mut pdf, 3, 30)];
        let newest = put_table(&mut pdf, &own, &format!("/Prev {oldest}"));
        let at = findr_needle(&pdf, b"trailer").unwrap();
        pdf.splice(at..at, *b"6 1\n0000000000 00001 f \n");
        let xref = open_at(pdf, newest);
        for _ in 0..2 {
            for number in [6, 8, 9] {
                assert_eq!(xref.look_up(id(number)), (Found::Nothing, None), "{number}");
                assert_eq!(xref.get::<u32>(id(number)), None, "{number}");
                assert!(!xref.may_have_lost(id(number)), "{number}");
            }
            assert_eq!(numbers(&xref, [5, 7]), [Some(5), Some(7)]);
        }
    }

    /// Adds a table with these subsections of rows, `None` for a free one.
    fn put_rows(
        pdf: &mut Vec<u8>,
        subsections: &[(usize, &[Option<usize>])],
        root: usize,
        more: &str,
    ) -> usize {
        let at = pdf.len();
        let mut table = "xref\n".to_string();
        for (first, rows) in subsections {
            table += &format!("{first} {}\n", rows.len());
            for row in *rows {
                table += &match row {
                    Some(at) => format!("{at:010} 00000 n \n"),
                    None => "0000000000 00001 f \n".into(),
                };
            }
        }
        pdf.extend(format!("{table}trailer\n<< /Size 99 /Root {root} 0 R {more} >>\n").bytes());
        at
    }

    /// Reads the objects twice and in both orders.
    fn assert_finds(xref: &XRef, expected: &[(u32, Found)], name: &str) {
        for (number, found) in expected.iter().chain(expected.iter().rev()) {
            assert_eq!(xref.find(id(*number)), *found, "{name}, {number}");
            assert_eq!(xref.look_up(id(*number)).0, *found, "{name}, {number}");
            xref.get::<Object<'_>>(id(*number));
        }
        assert!(!xref.is_rebuilt(), "{name}");
    }

    #[test]
    fn a_shifted_table_loses_no_object() {
        let mut pdf = b"%PDF-1.7\n".to_vec();
        let entries = [
            put(&mut pdf, 1, 10),
            put(&mut pdf, 2, "<< /Type /Catalog /Pages 3 0 R >>"),
            put(&mut pdf, 3, "<< /Type /Pages /Kids [] /Count 0 >>"),
            put(&mut pdf, 4, 40),
            put(&mut pdf, 5, 50),
        ];
        let past = [1 << 20; 2];
        for (name, past) in [("shifted", &past[..0]), ("with rows past the end", &past)] {
            let mut pdf = pdf.clone();
            let own = entries.iter().map(|(_, at)| Some(*at));
            let past = past.iter().map(|at| Some(*at));
            let rows: Vec<_> = [None].into_iter().chain(own).chain(past).collect();
            let table = put_rows(&mut pdf, &[(1, &rows)], 2, "");
            let xref = open_at(pdf, table);
            let mut expected = entries
                .map(|(number, at)| (number as u32, copy_at(at)))
                .to_vec();
            expected.push((9, Found::Nothing));
            assert_finds(&xref, &expected, name);
            assert_eq!(
                numbers(&xref, [1, 4, 5]),
                [Some(10), Some(40), Some(50)],
                "{name}"
            );
            assert!(!xref.is_sound(), "{name}");
            let places = xref.object_places().unwrap();
            for (number, at) in entries {
                assert!(
                    places.contains(&(id(number as u32), ObjectPlace::Offset(at))),
                    "{name}"
                );
            }
        }
    }

    #[test]
    fn what_an_update_frees_is_gone_wherever_its_other_rows_lead() {
        let (mut pdf, mut entries) = start();
        entries.extend([5, 6, 12].map(|number| put(&mut pdf, number, number)));
        let oldest = put_table(&mut pdf, &entries, "");
        let (four, five, twelve) = (entries[2].1, entries[3].1, entries[5].1);
        let (_, six) = put(&mut pdf, 6, 61);
        for (name, number, at, expected) in [
            ("to its object", 6, six, [row(five), row(six)]),
            ("past the header", 6, six + 3, [row(five), copy_at(six)]),
            ("to another object", 6, four, [row(five), copy_at(six)]),
            // It may be another object that is freed.
            ("to the next object", 5, six, [doubted(five), copy_at(six)]),
        ] {
            let mut pdf = pdf.clone();
            let more = format!("/Prev {oldest}");
            let rows: [(_, &[_]); 2] = [(number, &[Some(at)]), (12, &[None])];
            let newest = put_rows(&mut pdf, &rows, 1, &more);
            let xref = open_at(pdf, newest);
            let is_known = number == 6;
            let (four, freed) = match is_known {
                true => (row(four), Found::Nothing),
                false => (doubted(four), doubted(twelve)),
            };
            let [five, six] = expected;
            let expected = [(4, four), (5, five), (6, six), (12, freed)];
            assert_finds(&xref, &expected, name);
            assert_eq!(numbers(&xref, [5, 6]), [Some(5), Some(61)], "{name}");
            assert!(!xref.may_have_lost(id(12)), "{name}");
            let places = xref.object_places().unwrap();
            let is_there = places.iter().any(|(listed, _)| *listed == id(12));
            assert_eq!(is_there, !is_known, "{name}");
        }
    }

    #[test]
    fn a_free_row_moves_as_far_as_the_rows_around_it() {
        let (mut pdf, mut entries) = start();
        entries.extend([5, 6, 7, 8, 20, 21, 22, 23].map(|n| put(&mut pdf, n, n)));
        let oldest = put_table(&mut pdf, &entries, "");
        let old = |number: usize| entries.iter().find(|(n, _)| *n == number).unwrap().1;
        let [(_, six), (_, eight), (_, twenty)] =
            [6, 8, 20].map(|number| put(&mut pdf, number, number * 10));
        put(&mut pdf, 30, 30);

        // Objects 6 to 8 and 20 to 22, of which 7 and 21 are freed.
        let rows: [(_, &[_]); 2] = [
            (5, &[Some(six), None, Some(eight)]),
            (22, &[Some(twenty), None]),
        ];
        let more = format!("/Prev {oldest}");
        let mut shifted = pdf.clone();
        let newest = put_rows(&mut shifted, &rows, 1, &more);
        let expected = [
            (5, copy_at(old(5))),
            (6, copy_at(six)),
            (7, Found::Nothing),
            (8, copy_at(eight)),
            (20, copy_at(twenty)),
            (21, Found::Nothing),
            (22, copy_at(old(22))),
            (23, copy_at(old(23))),
            (30, Found::Nothing),
        ];
        assert_finds(&open_at(shifted, newest), &expected, "two shifts");

        // Nobody can tell which object is freed.
        let rows: [(_, &[_]); 1] = [(5, &[Some(eight), None, Some(six)])];
        let newest = put_rows(&mut pdf, &rows, 1, &more);
        let expected = [
            (4, doubted(old(4))),
            (5, doubted(old(5))),
            (6, copy_at(six)),
            (8, copy_at(eight)),
            (23, doubted(old(23))),
            (30, doubted(pdf_find(&pdf, "30 0 obj"))),
            (31, Found::Nothing),
        ];
        let xref = open_at(pdf, newest);
        assert_finds(&xref, &expected, "no shift");
        let places = xref.object_places().unwrap();
        assert!(places.iter().any(|(listed, _)| *listed == id(30)));
        assert!(places.iter().all(|(listed, _)| *listed != id(31)));
    }

    #[test]
    fn a_row_without_a_known_shift_puts_what_older_tables_list_in_doubt() {
        let (mut pdf, mut entries) = start();
        let more = [5, 6, 7, 11, 12, 13, 14, 15, 20, 21];
        entries.extend(more.map(|number| put(&mut pdf, number, number)));
        let oldest = put_table(&mut pdf, &entries, "");
        let old = |number: usize| entries.iter().find(|(n, _)| *n == number).unwrap().1;
        let [six, seven, twenty] = [6, 7, 20].map(|n| put(&mut pdf, n, n * 10).1);
        let check = |name: &str, pdf: Vec<u8>, newest, expected: &[(u32, Found)]| {
            let xref = open_at(pdf, newest);
            assert_finds(&xref, expected, name);
            let places = xref.object_places().unwrap();
            for (number, found) in expected {
                if let Found::Row(place) | Found::Scanned { place, .. } = found {
                    assert!(places.contains(&(id(*number), *place)), "{name}, {number}");
                }
            }
            xref
        };
        let more = format!("/Prev {oldest}");
        // Written as 5 and 6.
        let shifted = [Some(six), Some(seven)];
        let beside = |rows: (usize, &[Option<usize>])| {
            let mut pdf = pdf.clone();
            let newest = put_rows(&mut pdf, &[(5, &shifted), rows], 1, &more);
            (pdf, newest)
        };

        for (name, rows) in [
            ("free", &[None][..]),
            ("past a header", &[Some(old(12) + 3), None]),
        ] {
            let (pdf, newest) = beside((12, rows));
            let doubted = [1, 4, 5, 11, 12, 13, 14, 15].map(|n| (n as u32, doubted(old(n))));
            let new = [(6, copy_at(six)), (7, copy_at(seven)), (99, Found::Nothing)];
            let xref = check(name, pdf, newest, &[&doubted[..], &new].concat());
            let values = [4, 5, 6, 7, 11, 12, 13].map(|number| xref.get::<u32>(id(number)));
            assert_eq!(values, [40, 5, 60, 70, 11, 12, 13].map(Some), "{name}");
        }

        let (head, newest) = beside((0, &[None]));
        let expected = [1, 4, 11, 12, 21].map(|number| (number as u32, row(old(number))));
        check("the head of the free rows", head, newest, &expected);

        let (other, newest) = beside((20, &[Some(old(4))]));
        let expected = [
            (20, doubted(twenty)),
            (21, doubted(old(21))),
            (4, doubted(old(4))),
        ];
        check("at another object", other, newest, &expected);

        let mut packed = pdf.clone();
        let (_, stream) = put(&mut packed, 30, members(&[(12, "120")]));
        let newest = packed.len();
        let plain = |at: usize| [1, (at >> 8) as u8, at as u8, 0];
        let rows = [plain(six), plain(seven), plain(stream), [2, 0, 30, 0]].concat();
        let dict = format!("/W [1 2 1] /Index [5 2 30 1 12 1] {more}");
        packed.extend(section(&dict, &rows));
        let place = ObjectPlace::Packed {
            stream: 30,
            index: 0,
        };
        let expected = [(12, Found::Row(place)), (13, doubted(old(13)))];
        let xref = check("packed", packed, newest, &expected);
        assert_eq!(numbers(&xref, [12]), [Some(120)]);

        let (mut newer, second) = beside((12, &[None]));
        let newest = put_table(&mut newer, &[(13, old(13))], &format!("/Prev {second}"));
        let expected = [(12, doubted(old(12))), (13, row(old(13)))];
        check("under a newer section", newer, newest, &expected);
    }

    #[test]
    fn pages_without_their_tree_are_found_also_in_doubt() {
        let (mut pdf, mut entries) = start();
        let page =
            |width| format!("<< /Type /Page /MediaBox [0 0 {width} {width}] /Contents 4 0 R >>");
        entries.push(put(&mut pdf, 2, "<< /Type /Pages >>"));
        entries
            .extend([(5, 50), (6, 60)].map(|(number, width)| put(&mut pdf, number, page(width))));
        entries.remove(1);
        let oldest = put_table(&mut pdf, &entries, "");
        let [seven, eight] = [7, 8].map(|number| put(&mut pdf, number, page(number * 10)).1);
        // Written as 6 and 7, beside a row that nobody knows the object of.
        let rows: [(_, &[_]); 2] = [(6, &[Some(seven), Some(eight)]), (12, &[None])];
        let newest = put_rows(&mut pdf, &rows, 1, &format!("/Prev {oldest}"));
        let pdf = crate::pdf::Pdf::new(end(pdf, newest)).unwrap();
        assert!(!pdf.xref().is_rebuilt());
        let widths = pdf.pages().iter().map(|page| page.media_box().x1);
        assert_eq!(widths.collect::<Vec<_>>(), [50.0, 60.0, 70.0, 80.0]);
    }

    #[test]
    fn a_doubted_free_row_hides_the_older_row() {
        let (mut pdf, mut entries) = start();
        entries.extend([5, 6, 7].map(|n| put(&mut pdf, n, n)));
        let oldest = put_table(&mut pdf, &entries, "");
        let [(_, eight), (_, nine)] = [8, 9].map(|n| put(&mut pdf, n, n));
        let rows: [(_, &[_]); 1] = [(5, &[Some(eight), None, Some(nine)])];
        let newest = put_rows(&mut pdf, &rows, 1, &format!("/Prev {oldest}"));
        let xref = open_at(pdf, newest);
        let expected = [
            (6, doubted(entries[4].1)),
            (8, copy_at(eight)),
            (9, copy_at(nine)),
        ];
        assert_finds(&xref, &expected, "no shift");
        assert_eq!(numbers(&xref, [6]), [Some(6)]);
    }

    fn pdf_find(pdf: &[u8], text: &str) -> usize {
        find_needle(pdf, text.as_bytes()).unwrap()
    }

    #[test]
    fn a_free_row_of_a_table_before_its_stream_counts() {
        let (mut pdf, mut entries) = start();
        entries.extend([5, 6].map(|number| put(&mut pdf, number, number)));
        let oldest = put_table(&mut pdf, &entries, "");
        let (_, six) = put(&mut pdf, 6, 60);
        for (name, at) in [("a wrong offset", six + 3), ("a right one", six)] {
            let mut pdf = pdf.clone();
            // The place of the stream is written once it is known.
            let more = format!("/XRefStm 0000000000 /Prev {oldest}");
            let rows: [(_, &[_]); 1] = [(5, &[None, Some(at)])];
            let newest = put_rows(&mut pdf, &rows, 1, &more);
            put(&mut pdf, 5, 51);
            let stream = pdf.len();
            pdf.extend(section("/W [1 2 1] /Index [3 1]", &[0, 0, 0, 0]));
            let place = findr_needle(&pdf, b"/XRefStm ").unwrap() + 9;
            pdf[place..place + 10].copy_from_slice(format!("{stream:010}").as_bytes());
            let xref = open_at(pdf, newest);
            let expected = [(3, Found::Nothing), (5, Found::Nothing)];
            assert_finds(&xref, &expected, name);
            assert_eq!(numbers(&xref, [6]), [Some(60)], "{name}");
        }
    }

    #[test]
    fn a_newer_copy_that_nobody_can_read_is_told() {
        let lost = "<< /A [1 >>";
        // Copies of object 5, or objects under another number, and which of them is given.
        for (name, copies, place, newer_unread) in [
            ("one copy", &[(5, "50")][..], Some(0), false),
            ("a newer one", &[(5, "50"), (5, "51")], Some(1), false),
            (
                "a damaged newer one",
                &[(5, "50"), (5, lost)],
                Some(0),
                true,
            ),
            (
                "a damaged older one",
                &[(5, lost), (5, "50")],
                Some(1),
                false,
            ),
            (
                "an unread stream after it",
                &[(5, "50"), (6, UNREAD)],
                Some(0),
                true,
            ),
            (
                "an unread stream before it",
                &[(6, UNREAD), (5, "50")],
                Some(1),
                false,
            ),
            ("no copy that reads", &[(5, lost)], None, true),
        ] {
            let (mut pdf, mut entries) = start();
            let places: Vec<_> = copies
                .iter()
                .map(|(number, copy)| put(&mut pdf, *number, copy).1)
                .collect();
            entries.push((5, entries[2].1 + 3));
            let newest = put_table(&mut pdf, &entries, "");
            let xref = open_at(pdf, newest);
            let expected = match place {
                Some(index) => Found::Scanned {
                    place: ObjectPlace::Offset(places[index]),
                    newer_unread,
                },
                None => Found::Lost(Some(ObjectPlace::Offset(places[0]))),
            };
            let (found, object) = xref.look_up(id(5));
            assert_eq!(found, expected, "{name}");
            assert_eq!(object.is_some(), place.is_some(), "{name}");
            assert!(!xref.is_torn(id(5)), "{name}");
            assert_eq!(xref.may_have_lost(id(5)), place.is_none(), "{name}");
            let newest = copies.iter().rposition(|(number, _)| *number == 5).unwrap();
            let newest = (id(5), ObjectPlace::Offset(places[newest]));
            assert!(xref.object_places().unwrap().contains(&newest), "{name}");
        }
    }

    #[test]
    fn an_object_in_an_older_copy_of_a_stream_is_told() {
        let place = ObjectPlace::Packed {
            stream: 6,
            index: 0,
        };
        let older = |place| Found::Scanned {
            place,
            newer_unread: true,
        };
        for (name, newer, expected) in [
            ("one copy", "", Found::Row(place)),
            (
                "a damaged newer one",
                "6 0 obj\n<< /A [1 >>\nendobj\n",
                older(place),
            ),
            (
                "a newer one that does not unpack",
                &format!("6 0 obj\n{UNREAD}\nendobj\n"),
                older(ObjectPlace::Replaced),
            ),
        ] {
            let (mut pdf, mut entries) = start();
            put(&mut pdf, 6, members(&[(7, "70")]));
            pdf.extend(newer.bytes());
            entries.push((6, entries[2].1 + 3));
            let oldest = put_table(&mut pdf, &entries, "");
            let newest = pdf.len();
            let dict = format!("/W [1 1 1] /Index [7 1] /Prev {oldest}");
            pdf.extend(section(&dict, &[2, 6, 0]));
            let xref = open_at(pdf, newest);
            assert_finds(&xref, &[(7, expected)], name);
            assert_eq!(numbers(&xref, [7]), [Some(70)], "{name}");
            assert_eq!(xref.packed_object_data(id(7)), Some(&b"70 "[..]), "{name}");
        }
    }

    #[test]
    fn a_newer_copy_that_no_table_lists_does_not_count_beside_a_sound_row() {
        for (name, newer) in [
            ("a damaged one", (5, "<< /A [1 >>")),
            ("a readable one", (5, "51")),
            ("an unread stream", (8, UNREAD)),
            ("a stream that can't be read", (6, UNREAD)),
        ] {
            let (mut pdf, mut entries) = start();
            entries.push(put(&mut pdf, 5, 50));
            entries.push(put(&mut pdf, 6, members(&[(7, "70")])));
            let oldest = put_table(&mut pdf, &entries, "");
            let newest = pdf.len();
            let dict = format!("/W [1 1 1] /Index [7 1] /Prev {oldest}");
            pdf.extend(section(&dict, &[2, 6, 0]));
            put(&mut pdf, newer.0, newer.1);
            let xref = open_at(pdf, newest);
            let packed = ObjectPlace::Packed {
                stream: 6,
                index: 0,
            };
            let expected = [(5, row(entries[3].1)), (7, Found::Row(packed))];
            assert_finds(&xref, &expected, name);
            assert_eq!(numbers(&xref, [5, 7]), [Some(50), Some(70)], "{name}");
            assert!(xref.is_sound(), "{name}");
        }
    }

    #[test]
    fn a_row_that_leads_to_nothing_or_into_a_whole_object_is_none() {
        let (mut pdf, mut entries) = start();
        let string = put(&mut pdf, 5, "(a string)");
        let stream = put(&mut pdf, 8, "<< /Length 3 >>\nstream\nabc\nendstream");
        let table = |entries: &[(usize, usize)], mut pdf: Vec<u8>| {
            let newest = put_table(&mut pdf, entries, "");
            open_at(pdf, newest)
        };
        entries.extend([string, stream]);
        for (name, at, leads_nowhere) in [
            ("at 0", 0, true),
            ("past the end", 1 << 20, true),
            ("at an object", string.1, true),
            ("in an object", string.1 + 12, true),
            ("in a stream", stream.1 + 32, true),
        ] {
            let mut entries = entries.clone();
            entries.push((6, at));
            let xref = table(&entries, pdf.clone());
            let found = match leads_nowhere {
                true => Found::Nothing,
                false => Found::Lost(Some(ObjectPlace::Offset(at))),
            };
            assert_eq!(xref.look_up(id(6)), (found, None), "{name}");
            assert!(!xref.is_sound(), "{name}");

            let mut pdf = pdf.clone();
            entries.push(put(&mut pdf, 7, UNREAD));
            let xref = table(&entries, pdf);
            assert!(matches!(xref.find(id(6)), Found::Lost(_)), "{name}");
            assert!(!xref.is_sound(), "{name}");
        }
        let damaged = put(&mut pdf, 6, "<< /A [1 >>");
        entries.push(damaged);
        let xref = table(&entries, pdf);
        let place = ObjectPlace::Offset(damaged.1);
        assert_eq!(xref.look_up(id(6)), (Found::Lost(Some(place)), None));
        assert!(!xref.is_sound());
    }

    #[test]
    fn a_row_into_a_stream_leads_nowhere_only_if_its_length_is_right() {
        for filter in ["", "/Filter /FlateDecode "] {
            for (length, found) in [(15, Some(Found::Nothing)), (999, None)] {
                let (mut pdf, mut entries) = start();
                let at = put(
                    &mut pdf,
                    6,
                    format!("<< /Length {length} {filter}>>\nstream\nJUNKJUNKJUNKJUN\nendstream"),
                );
                let inside = pdf_find(&pdf, "JUNK") + 4;
                entries.extend([at, (5, inside)]);
                let newest = put_table(&mut pdf, &entries, "");
                let lost = Found::Lost(Some(ObjectPlace::Offset(inside)));
                let name = format!("{length} {filter}");
                assert_finds(&open_at(pdf, newest), &[(5, found.unwrap_or(lost))], &name);
            }
        }
    }

    /// The text of a page, as it is and with Flate, and what its dictionary says of that.
    fn texts(text: &str) -> [(&'static str, Vec<u8>); 2] {
        [
            ("", text.into()),
            ("/Filter /FlateDecode", deflated(text.as_bytes())),
        ]
    }

    /// An object whose stream has the wrong length, without what ends it.
    fn unended(number: usize, dict: &str, data: &[u8]) -> Vec<u8> {
        let head = format!("{number} 0 obj\n<< /Length 99999999 {dict} >>\nstream\n");
        [head.as_bytes(), data].concat()
    }

    /// What a save puts behind a file that ends inside an object.
    const APPENDED: &str = "\nendobj\n8 0 obj\n<< /Length 3 >>\nstream\nabc\nendstream\nendobj\n";

    fn raw(xref: &XRef, number: u32) -> Option<Vec<u8>> {
        let stream = xref.get::<Stream<'_>>(id(number))?;
        Some(stream.raw_data().into_owned())
    }

    #[test]
    fn a_torn_stream_counts_last_and_in_doubt_whatever_follows_it() {
        for (dict, data) in texts("BT (first line) Tj (second line) Tj (third line) Tj ET") {
            let cut = &data[..data.len() * 2 / 3 - 1];
            for has_older in [true, false] {
                for appended in ["", APPENDED] {
                    let (mut pdf, mut entries) = start();
                    let older = put(&mut pdf, 5, "<< /Length 3 >>\nstream\nold\nendstream").1;
                    if !has_older {
                        pdf.truncate(older);
                    }
                    // The table stands before the object, as in a file cut off in its text.
                    let mut with_table = |at| {
                        let mut pdf = pdf.clone();
                        entries.truncate(3);
                        entries.push((5, at));
                        let newest = put_table(&mut pdf, &entries, "");
                        pdf.extend(format!("startxref\n{newest:03}\n%%EOF\n").bytes());
                        pdf
                    };
                    let torn = with_table(0).len();
                    let mut pdf = with_table(torn);
                    pdf.extend(unended(5, dict, cut));
                    pdf.extend(appended.bytes());

                    let (found, shown) = match has_older {
                        true => (doubted(older), &b"old"[..]),
                        false => (doubted(torn), cut),
                    };
                    let by_table = root_xref(pdf.clone().into(), b"").unwrap();
                    assert!(!by_table.is_rebuilt());
                    for xref in [by_table, scan_of(pdf)] {
                        let name = format!("{dict:?}, {has_older}, {appended:?}");
                        assert_eq!(xref.find(id(5)), found, "{name}");
                        assert_eq!(raw(&xref, 5).as_deref(), Some(shown), "{name}");
                        assert_eq!(xref.is_torn(id(5)), !has_older, "{name}");
                        let newest = (id(5), ObjectPlace::Offset(torn));
                        assert!(xref.object_places().unwrap().contains(&newest), "{name}");
                        assert!(!xref.is_sound(), "{name}");
                    }
                }
            }
        }
    }

    #[test]
    fn a_stream_with_a_wrong_length_ends_at_its_own_endstream() {
        let text = "BT\nxref\n0 1\ntrailer\n<< >>\nstartxref\n0\nendobj\n7 0 objects\nET";
        for (dict, data) in texts(text) {
            let (mut pdf, mut entries) = start();
            let at = pdf.len();
            entries.push((5, at));
            pdf.extend(unended(5, dict, &data));
            pdf.extend(b"\nendstream\nendobj\n");
            entries.push(put(&mut pdf, 6, 60));
            let newest = put_table(&mut pdf, &entries, "");
            let pdf = end(pdf, newest);
            for (xref, found) in [
                (root_xref(pdf.clone(), b"").unwrap(), row(at)),
                (scan_of(pdf), copy_at(at)),
            ] {
                assert_eq!(xref.find(id(5)), found, "{dict:?}");
                assert_eq!(raw(&xref, 5), Some(data.clone()), "{dict:?}");
                assert!(!xref.is_torn(id(5)), "{dict:?}");
            }
        }
    }

    #[test]
    fn what_is_in_a_torn_object_stream_counts_last_and_in_doubt() {
        for (dict, data) in texts("5 0 6 3 50 60") {
            let answers = ["", APPENDED].map(|appended| {
                let (mut pdf, entries) = start();
                let six = put(&mut pdf, 6, 61).1;
                pdf.extend(b"trailer\n<< /Root 1 0 R >>\n");
                let nine = pdf.len();
                let dict = format!("/Type /ObjStm /N 2 /First 8 {dict}");
                pdf.extend(unended(9, &dict, &data));
                pdf.extend(appended.bytes());
                let rows = entries.iter().copied().chain([(9, nine)]);
                let rows = rows.map(|(number, at)| (number as u32, EntryType::Normal(at)));
                let packed = [(5, 0), (6, 1)].map(|(n, index)| (n, EntryType::ObjStream(9, index)));
                [
                    with_rows(pdf.clone(), rows.chain(packed)),
                    scan_of(pdf.clone()),
                ]
                .map(|xref| {
                    let place = ObjectPlace::Packed {
                        stream: 9,
                        index: 0,
                    };
                    let five = Found::Scanned {
                        place,
                        newer_unread: true,
                    };
                    assert_eq!(xref.find(id(5)), five, "{dict}, {appended:?}");
                    assert_eq!(xref.find(id(6)), doubted(six), "{dict}, {appended:?}");
                    assert_eq!(numbers(&xref, [5, 6]), [Some(50), Some(61)], "{dict}");
                    assert_eq!([5, 6, 9].map(|n| xref.is_torn(id(n))), [true, false, true]);
                    (1..8)
                        .map(|number| xref.find(id(number)))
                        .collect::<Vec<_>>()
                })
            });
            assert_eq!(answers[0], answers[1], "{dict}");
        }
    }

    #[test]
    fn a_new_table_does_not_make_what_is_torn_certain() {
        for (dict, data) in texts("5 0 6 3 50 60") {
            let (mut pdf, entries) = start();
            let seven = pdf.len();
            let dict = format!("/Type /ObjStm /N 2 /First 8 {dict}");
            pdf.extend(unended(7, &dict, &data));
            pdf.extend(b"\nendobj\n");
            let newest = pdf.len();
            let plain = |at: usize| [1, (at >> 8) as u8, at as u8, 0];
            let offsets = entries.iter().map(|(_, at)| *at).chain([seven]);
            let mut rows: Vec<_> = offsets.map(plain).collect();
            rows.extend([[2, 0, 7, 0], [2, 0, 7, 1]]);
            let index = "/W [1 2 1] /Index [1 2 4 1 7 1 5 2]";
            pdf.extend(section(index, &rows.concat()));
            let table = end(pdf, newest);
            let appended = [table.as_ref(), APPENDED.as_bytes()].concat();
            for (name, pdf) in [("new table", table), ("appended", appended.into())] {
                let xref = root_xref(pdf, b"").unwrap();
                assert!(!xref.is_rebuilt() && !xref.is_sound(), "{name}, {dict}");
                assert_eq!(numbers(&xref, [4, 5, 6]), [40, 50, 60].map(Some));
                for (number, index) in [(5, 0), (6, 1)] {
                    let found = Found::Scanned {
                        place: ObjectPlace::Packed { stream: 7, index },
                        newer_unread: true,
                    };
                    assert_eq!(xref.find(id(number)), found, "{name}, {dict}");
                    assert!(xref.is_torn(id(number)), "{name}, {dict}");
                }
                assert!(xref.is_torn(id(7)) && !xref.is_torn(id(4)), "{name}");
            }
        }
    }

    #[test]
    fn files_whose_pages_are_in_a_torn_object_stream_open() {
        for name in ["issue154", "issue234"] {
            let data = std::fs::read(format!("../tests/pdfs/load/{name}.pdf")).unwrap();
            let pdf = crate::pdf::Pdf::new(data).unwrap();
            assert_eq!(pdf.pages().len(), 1, "{name}");
        }
    }

    #[test]
    fn torn_streams_do_not_each_search_the_whole_file() {
        // Only the first kind has headers that start a line.
        for (before, after) in [("\n", "\n"), (")", "\nendstream")] {
            let mut pdf = format!("%PDF-1.7\n{SCAN_HEAD}trailer\n<< /Root 1 0 R >>\n").into_bytes();
            for number in 10..30_010 {
                pdf.extend(before.bytes());
                pdf.extend(unended(number, "", b"abc"));
                pdf.extend(after.bytes());
            }
            let started = std::time::Instant::now();
            let xref = scan_of(pdf);
            let read = (10..30_010).filter(|number| raw(&xref, *number).as_deref() == Some(b"abc"));
            assert_eq!(read.count(), 30_000);
            assert!(started.elapsed().as_secs() < 10);
        }
    }

    #[test]
    fn a_stream_that_a_scan_ends_elsewhere_is_in_doubt() {
        // The stream's data, with an `endstream` word after two bytes.
        let data = "ABendstreamCDEFGH";
        let body = format!("<< /Length 7 0 R >>\nstream\n{data}\nendstream");
        for (name, build) in [
            ("no row for the length", 0),
            ("the last length copy is garbage", 1),
            ("the length is packed with a wrong value", 2),
            ("the right length is quoted in the data", 3),
        ] {
            let (mut pdf, mut entries) = start();
            let wrong = entries[1].1;
            let stream = match build {
                3 => {
                    entries.push(put(&mut pdf, 7, "2"));
                    let quoted = "ABendstream\n7 0 obj\n36\nendobj\nCDEFGH";
                    assert_eq!(quoted.len(), 36);
                    put(
                        &mut pdf,
                        6,
                        format!("<< /Length 7 0 R >>\nstream\n{quoted}\nendstream"),
                    )
                }
                _ => put(&mut pdf, 6, &body),
            };
            match build {
                0 => {
                    put(&mut pdf, 7, "17");
                }
                1 => {
                    entries.push(put(&mut pdf, 7, "2"));
                    put(&mut pdf, 7, "@@@@");
                }
                2 => {
                    entries.push((7, wrong));
                    put(&mut pdf, 7, "17");
                    let packed_body = "7 0 2";
                    put(
                        &mut pdf,
                        9,
                        format!(
                            "<< /Type /ObjStm /N 1 /First 4 /Length {} >>\nstream\n{packed_body}\nendstream",
                            packed_body.len()
                        ),
                    );
                }
                _ => {}
            }
            entries.push((6, wrong));
            let newest = put_table(&mut pdf, &entries, "");
            let xref = open_at(pdf, newest);
            // No table lists the garbage, and the listed length leads to an end.
            let expected = match name {
                "the last length copy is garbage" => copy_at(stream.1),
                _ => doubted(stream.1),
            };
            assert_eq!(xref.find(id(6)), expected, "{name}");
            assert_eq!(raw(&xref, 6).as_deref(), Some(b"AB".as_slice()), "{name}");
        }
    }

    #[test]
    fn a_row_that_leads_to_another_object_is_one_whatever_type_is_asked_for() {
        let (mut pdf, mut entries) = start();
        let own = entries[2].1;
        entries[2].1 = entries[0].1;
        let newest = put_table(&mut pdf, &entries, "");
        for read_first in [false, true] {
            let xref = open_at(pdf.clone(), newest);
            if read_first {
                xref.look_up(id(4));
            }
            assert_eq!(numbers(&xref, [4]), [Some(40)]);
            assert_eq!(xref.get::<Dict<'_>>(id(4)), None);
            assert_eq!(xref.find(id(4)), copy_at(own));
        }
    }

    #[test]
    fn an_object_with_the_header_of_another_is_misnumbered() {
        let data = std::fs::read("../tests/pdfs/load/issue356.pdf").unwrap();
        let xref = root_xref(data.into(), b"").unwrap();
        let (found, object) = xref.look_up(id(41));
        assert!(
            matches!(found, Found::Misnumbered(ObjectPlace::Offset(_))),
            "{found:?}"
        );
        assert!(object.is_some());
        assert!(!xref.is_sound());
    }

    #[test]
    fn a_file_opened_by_a_scan_is_not_sound() {
        let (mut pdf, mut entries) = start();
        entries.push(put(&mut pdf, 5, "<< /A [1 >>"));
        let newest = put_table(&mut pdf, &entries[..3], "");
        assert!(open_at(pdf.clone(), newest).is_sound());

        let xref = scan_of(pdf);
        assert!(xref.is_rebuilt() && !xref.is_sound());
        assert_eq!(xref.find(id(4)), copy_at(entries[2].1));
        let place = ObjectPlace::Offset(entries[3].1);
        assert_eq!(xref.look_up(id(5)), (Found::Lost(Some(place)), None));
        assert_eq!(xref.look_up(id(6)), (Found::Nothing, None));
    }

    #[test]
    fn a_newer_copy_with_a_damaged_header_is_told() {
        for (name, newer, skipped, is_told) in [
            ("damaged", "5 0 oXj\n51\nendobj\n", 0, true),
            ("zeros", "\0\0\0\0\0\0\0\n51\nendobj\n", 0, true),
            ("of a listed object", "4 0 obj\n51\nendobj\n", 0, true),
            ("of an unlisted object", "3 0 obj\n51\nendobj\n", 0, false),
            (
                "in another object",
                "3 0 obj\n(a string)\nendobj\n",
                12,
                false,
            ),
            ("past the end", "", 1 << 20, false),
        ] {
            let (mut pdf, mut entries) = start();
            let older = put(&mut pdf, 5, 50);
            entries.push(older);
            let oldest = put_table(&mut pdf, &entries, "");
            let right = put(&mut pdf, 6, 60);
            let at = pdf.len() + skipped;
            pdf.extend(newer.bytes());
            let newest = put_table(&mut pdf, &[right, (5, at)], &format!("/Prev {oldest}"));
            let found = match is_told {
                true => doubted(older.1),
                false => copy_at(older.1),
            };
            assert_finds(&open_at(pdf, newest), &[(5, found)], name);
        }

        let (mut pdf, mut entries) = start();
        let older = put(&mut pdf, 5, 50);
        entries.push(older);
        let oldest = put_table(&mut pdf, &entries, "");
        let (_, six) = put(&mut pdf, 6, members(&[(5, "51")]));
        pdf[six + 4] = b'X';
        let newest = pdf.len();
        let rows = [2, 0, 6, 0, 1, (six >> 8) as u8, six as u8, 0];
        let dict = format!("/W [1 2 1] /Index [5 2] /Prev {oldest}");
        pdf.extend(section(&dict, &rows));
        let expected = [(5, doubted(older.1))];
        assert_finds(&open_at(pdf, newest), &expected, "of its object stream");
    }

    #[test]
    fn what_is_in_an_attached_file_is_no_object_of_this_one() {
        let stream = "8 0 obj\n<< /Length 3 >>\nstream\nabc\nendstream\nendobj\n";
        let attached = format!("%PDF-1.4\n7 0 obj\n77\nendobj\n{stream}%%EOF");
        // Its length is in an object stream, where the scan can't ask for it.
        let length = members(&[(12, &attached.len().to_string())]);
        let (mut pdf, mut entries) = start();
        let body = format!("<< /Length 12 0 R >>\nstream\n{attached}\nendstream");
        let six = put(&mut pdf, 6, body);
        entries.extend([six, put(&mut pdf, 10, length), (7, 1 << 20), (8, 1 << 20)]);
        let oldest = put_table(&mut pdf, &entries, "");
        let newest = pdf.len();
        let dict = format!("/W [1 1 1] /Index [12 1] /Prev {oldest}");
        pdf.extend(section(&dict, &[2, 10, 0]));
        for xref in [open_at(pdf.clone(), newest), scan_of(pdf.clone())] {
            assert_eq!(raw(&xref, 6).as_deref(), Some(attached.as_bytes()));
            for (number, text) in [(7, "7 0 obj"), (8, "8 0 obj")] {
                let lost = Found::Lost(Some(ObjectPlace::Offset(pdf_find(&pdf, text))));
                assert_eq!(xref.look_up(id(number)), (lost, None), "{number}");
            }
        }
    }

    #[test]
    fn a_long_chain_of_lengths_does_not_run_out_of_stack() {
        const STREAMS: usize = 20_000;
        let read = || {
            let (mut pdf, mut entries) = start();
            for number in 10..10 + STREAMS {
                let next = number + 1;
                let body = format!("<< /Length {next} 0 R >>\nstream\nab\nendstream");
                entries.push(put(&mut pdf, number, body));
            }
            let newest = put_table(&mut pdf, &entries, "");
            let first = entries[3].1;
            let found = [row(first), copy_at(first)];
            for (xref, found) in [open_at(pdf.clone(), newest), scan_of(pdf)]
                .iter()
                .zip(found)
            {
                assert_eq!(xref.find(id(10)), found);
                assert_eq!(raw(xref, 10).as_deref(), Some(&b"ab"[..]));
            }
        };
        let thread = std::thread::Builder::new().stack_size(2 << 20);
        thread.spawn(read).unwrap().join().unwrap();
    }

    #[test]
    fn rows_behind_a_large_object_stream_do_not_each_search_its_members() {
        const ROWS: u32 = 100_000;
        let (mut pdf, entries) = start();
        let objects: Vec<_> = (0..ROWS as usize).map(|n| (1_000_000 + n, "1")).collect();
        let stream = put(&mut pdf, 10, members(&objects));
        let plain = entries.into_iter().chain([stream]);
        let plain = plain.map(|(number, at)| (number as u32, EntryType::Normal(at)));
        let wrong = (100..100 + ROWS).map(|number| (number, EntryType::Normal(stream.1 + 80)));
        let xref = with_rows(pdf, plain.chain(wrong));
        let started = std::time::Instant::now();
        assert!((100..100 + ROWS).all(|number| xref.find(id(number)) == Found::Nothing));
        assert!(started.elapsed().as_secs() < 5);
    }

    #[test]
    fn a_row_to_where_no_object_can_be_leaves_its_copy_sure() {
        let open = "<< /Length 999 >>\nstream\nabc\nendstream";
        for (name, text, skipped, is_told) in [
            ("the word xref", "xref", 0, false),
            ("a row", "0000000", 3, false),
            ("the trailer", "trailer", 0, false),
            ("its dictionary", "/Root", 0, false),
            ("startxref", "startxref", 0, false),
            ("behind startxref", "startxref", 10, false),
            ("the end mark", "%%EOF", 0, false),
            ("blanks between objects", "\n \n% ", 1, false),
            ("a comment between objects", "% a 5", 2, false),
            ("blanks behind an open stream", "\n  \n", 1, false),
            ("the newest table", "xref\n6", 0, false),
            ("the end of the file", "%%EOF\n\n", 0, false),
            ("in an open stream", "abc", 0, true),
            ("a part that was lost", "\0\0", 0, true),
            ("a word between objects", "lost", 0, true),
        ] {
            let (mut pdf, mut entries) = start();
            let older = put(&mut pdf, 5, 50);
            entries.push(older);
            let oldest = put_table(&mut pdf, &entries, "");
            pdf = end(pdf, oldest).as_ref().to_vec();
            let six = put(&mut pdf, 6, 60);
            pdf.extend(b"\n \n% a 5 0 obj\n");
            let seven = put(&mut pdf, 7, open);
            pdf.extend(b"\n  \n");
            let eight = put(&mut pdf, 8, 80);
            pdf.extend([0; 20]);
            let nine = put(&mut pdf, 9, 90);
            pdf.extend(b"lost\n");
            let right = [six, seven, eight, nine, put(&mut pdf, 3, 30)];
            let table = |at| {
                let mut pdf = pdf.clone();
                let rows = [&right[..], &[(5, at)]].concat();
                let newest = put_table(&mut pdf, &rows, &format!("/Prev {oldest}"));
                let pdf = end(pdf, newest).as_ref().to_vec();
                [&pdf[..], b"\n"].concat()
            };
            let at = pdf_find(&table(0), text) + skipped;
            let found = match is_told {
                true => doubted(older.1),
                false => copy_at(older.1),
            };
            let xref = root_xref(table(at).into(), b"").unwrap();
            assert_finds(&xref, &[(5, found)], name);
        }
    }

    #[test]
    fn a_table_that_is_a_byte_or_two_off_leaves_no_object_in_doubt() {
        for off in [-2, -1, 1, 2] {
            let (mut pdf, entries) = start();
            let off_by = |rows: &[(usize, usize)]| {
                let moved = rows.iter().map(|(n, at)| (*n, at.strict_add_signed(off)));
                moved.collect::<Vec<_>>()
            };
            let older = [5, 15, 25, 115].map(|number| put(&mut pdf, number, number));
            let oldest = put_table(&mut pdf, &off_by(&[&entries[..], &older].concat()), "");
            pdf = end(pdf, oldest).as_ref().to_vec();
            let newer = [5, 15].map(|number| put(&mut pdf, number, number * 10));
            let more = format!("/Prev {oldest}");
            let newest = put_table(&mut pdf, &off_by(&newer), &more);
            let xref = open_at(pdf, newest);
            let own = [&entries[..], &newer, &older[2..]].concat();
            let own = own
                .iter()
                .map(|(number, at)| (*number as u32, copy_at(*at)));
            assert_finds(&xref, &own.collect::<Vec<_>>(), &off.to_string());
            let values = [Some(50), Some(150), Some(25), Some(115)];
            assert_eq!(numbers(&xref, [5, 15, 25, 115]), values, "{off}");
        }
    }

    #[test]
    fn line_ends_changed_on_the_way_leave_what_is_not_packed_sure() {
        let (mut pdf, mut entries) = start();
        entries.push(put(&mut pdf, 5, 50));
        let stream = "<< /Length 7 >>\nstream\nab\ncd\ne\nendstream";
        entries.push(put(&mut pdf, 6, stream));
        entries.push(put(&mut pdf, 8, members(&[(7, "70")])));
        let newest = put_table(&mut pdf, &entries, "");
        let pdf = end(pdf, newest);
        let lines = pdf.as_ref().split(|byte| *byte == b'\n');
        let pdf = lines.collect::<Vec<_>>().join(&b"\r\n"[..]);
        assert!(root_xref(pdf.clone().into(), b"").is_err());
        let xref = scan_of(pdf.clone());
        for (number, _) in entries {
            let at = pdf_find(&pdf, &format!("{number} 0 obj"));
            assert_eq!(xref.find(id(number as u32)), copy_at(at), "{number}");
        }
        assert_eq!(numbers(&xref, [4, 5, 7]), [Some(40), Some(50), Some(70)]);
        assert_eq!(raw(&xref, 6).as_deref(), Some(&b"ab\r\ncd\r\ne"[..]));
    }
}
