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
use crate::object::indirect::IndirectObject;
use crate::object::stream::DecodeFailure;
use crate::object::{Array, MaybeRef, ObjRef};
use crate::object::{DateTime, Dict};
use crate::object::{Object, ObjectLike};
use crate::pdf::PdfVersion;
use crate::reader::Reader;
use crate::reader::{Readable, ReaderContext, ReaderExt};
use crate::sync::{Arc, FxHashMap, FxHashSet, OnceLock, RwLock, RwLockExt};
use crate::trivia::is_white_space_character;
use crate::util::{find_needle, findr_needle};
use crate::{PdfData, object};
use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::iter;
use core::ops::{Deref, Range};

pub(crate) const XREF_ENTRY_LEN: usize = 20;

#[derive(Debug, Copy, Clone)]
pub(crate) enum XRefError {
    Unknown,
    TooLarge,
    Encryption(DecryptionError),
}

pub(crate) fn root_xref(data: PdfData, password: &[u8]) -> Result<XRef, XRefError> {
    let mut xref_map = FxHashMap::default();
    let xref_pos = find_last_xref_pos(data.as_ref()).ok_or(XRefError::Unknown)?;
    let trailer = populate_xref_impl(data.as_ref(), xref_pos, &mut xref_map)?;

    XRef::new(
        data.clone(),
        MapRepr {
            xref_map,
            ..MapRepr::default()
        },
        XRefInput::TrailerDictData(trailer),
        password,
    )
}

pub(crate) fn fallback(data: PdfData, password: &[u8]) -> Result<Option<XRef>, XRefError> {
    let (mut map, xref_input) = fallback_xref_map(&data, password)?;
    map.headers = vec![];

    if let Some(xref_input) = xref_input {
        match XRef::new(data.clone(), map, xref_input, password) {
            Ok(xref) => Ok(Some(xref)),
            Err(XRefError::Encryption(error)) => Err(XRefError::Encryption(error)),
            Err(_) => Ok(None),
        }
    } else {
        Ok(None)
    }
}

fn fallback_xref_map<'a>(
    data: &'a PdfData,
    password: &[u8],
) -> Result<(MapRepr, Option<XRefInput<'a>>), XRefError> {
    Scan::of(data, password).map(|scan| scan.into_map())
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
#[allow(dead_code)]
struct Header {
    id: ObjectIdentifier,
    offset: usize,
    is_plain: bool,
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

/// Every header outside a comment, in file order, with the plain ones marked.
fn candidates(data: &[u8]) -> Vec<Header> {
    let mut found = vec![];
    let mut pos = 0;
    let mut scanned = 0;
    let mut in_comment = false;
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
            found.push(Header {
                id,
                offset: start,
                is_plain,
            });
        }
    }
    found
}

#[derive(Debug, Clone, Copy)]
struct Copy {
    id: ObjectIdentifier,
    offset: usize,
    past: usize,
    readable: bool,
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

    fn entry(&self) -> EntryType {
        match self.packed {
            Some(packed) => EntryType::StreamCopy(self.offset, packed.index),
            None => EntryType::Normal(self.offset),
        }
    }

    fn root_marks(&self, data: &[u8]) -> RootMarks {
        match self.packed {
            Some(packed) => packed.marks,
            None => Reader::new(&data[self.offset..])
                .read_with_context::<IndirectObject<Dict<'_>>>(&ReaderContext::dummy())
                .map(|object| RootMarks::of(&object.get()))
                .unwrap_or_default(),
        }
    }
}

fn keep_highest<'a>(
    highest: &mut FxHashMap<ObjectIdentifier, Copy>,
    copies: impl IntoIterator<Item = &'a Copy>,
) {
    for copy in copies.into_iter().filter(|copy| copy.readable) {
        let current = highest.entry(copy.id).or_insert(*copy);
        if copy.rank() >= current.rank() {
            *current = *copy;
        }
    }
}

struct Extent {
    past: usize,
    /// Whether it is a stream whose length doesn't lead to its end.
    is_open: bool,
}

/// How far the object at `offset` reads, if it reads.
fn read_plain(
    data: &[u8],
    offset: usize,
    id: ObjectIdentifier,
    last: &FxHashMap<ObjectIdentifier, usize>,
    headers: &FxHashSet<usize>,
) -> Option<Extent> {
    let ctx = ReaderContext::dummy();
    let mut reader = Reader::new(data);
    reader.jump(offset);
    let mut value = reader.clone();
    value.read_without_context::<ObjectIdentifier>()?;
    value.skip_white_spaces_and_comments();
    if headers.contains(&value.offset()) || !value_starts(&data[value.offset()..]) {
        return None;
    }
    if let Some(dict) = value.read_with_context::<Dict<'_>>(&ctx) {
        value.skip_white_spaces_and_comments();
        if value.forward_tag(b"stream").is_some() {
            return stream_extent(data, value, &dict, last);
        }
    }
    let object = reader.read_with_context::<IndirectObject<Object<'_>>>(&ctx)?;
    (object.id() == &id).then(|| Extent {
        past: reader.offset(),
        is_open: false,
    })
}

fn stream_length(
    dict: &Dict<'_>,
    data: &[u8],
    last: &FxHashMap<ObjectIdentifier, usize>,
) -> Option<usize> {
    let reference = dict.get_ref(LENGTH)?;
    let id = ObjectIdentifier::new(reference.obj_number, reference.gen_number);
    let at = last.get(&id)?;
    let mut reader = Reader::new(&data[*at..]);
    reader
        .read_with_context::<IndirectObject<usize>>(&ReaderContext::dummy())
        .map(|object| object.get())
}

fn stream_extent(
    data: &[u8],
    mut reader: Reader<'_>,
    dict: &Dict<'_>,
    last: &FxHashMap<ObjectIdentifier, usize>,
) -> Option<Extent> {
    while matches!(reader.peek_byte(), Some(b' ' | b'\t')) {
        reader.read_byte();
    }
    let ends_line = [&b"\r\n"[..], b"\n", b"\r"];
    ends_line.iter().find_map(|end| reader.forward_tag(end))?;
    let start = reader.offset();
    let length = stream_length(dict, data, last).or_else(|| dict.get::<usize>(LENGTH));
    let end = length.and_then(|length| start.checked_add(length));
    if let Some(end) = end.filter(|end| *end <= data.len()) {
        reader.jump(end);
        reader.skip_white_spaces();
        if reader.forward_tag(b"endstream").is_some() {
            reader.skip_white_spaces();
            reader.forward_tag(b"endobj");
            return Some(Extent {
                past: reader.offset(),
                is_open: false,
            });
        }
    }
    Some(Extent {
        past: start,
        is_open: true,
    })
}

/// The streams without a confirmed length, for a walk through the file. Each is closed by an
/// `endstream` that no stream inside it takes. Until then nothing tells its text from the file's.
#[derive(Default)]
struct OpenStreams {
    count: usize,
    searched: usize,
    doubt: Vec<Range<usize>>,
}

impl OpenStreams {
    fn begin(&mut self, at: usize) {
        if self.count == 0 {
            self.doubt.push(at..usize::MAX);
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
                doubt.end = self.searched;
            }
        }
        self.searched = self.searched.max(at);
    }
}

/// Every copy in file order, without the headers inside what reads, and the parts of the file in
/// doubt.
fn walk(data: &[u8], found: &[Header]) -> (Vec<Copy>, Vec<Range<usize>>) {
    let last = found.iter().map(|header| (header.id, header.offset));
    let last: FxHashMap<_, _> = last.collect();
    let headers: FxHashSet<_> = found.iter().map(|header| header.offset).collect();
    let mut open = OpenStreams::default();
    let mut copies = vec![];
    let mut owned = 0;
    for &Header {
        id,
        offset,
        is_plain,
    } in found
    {
        if offset < owned {
            continue;
        }
        open.close_until(data, offset);
        let in_doubt = open.count > 0;
        if in_doubt && !is_plain {
            continue;
        }
        let extent = read_plain(data, offset, id, &last, &headers);
        owned = extent.as_ref().map_or(offset, |extent| extent.past);
        open.searched = open.searched.max(owned);
        copies.push(Copy {
            id,
            offset,
            past: owned,
            readable: extent.is_some(),
            is_open: extent.as_ref().is_some_and(|extent| extent.is_open),
            packed: None,
            in_doubt,
        });
        if extent.is_some_and(|extent| extent.is_open) {
            open.begin(owned);
        }
    }
    open.close_until(data, data.len());
    (copies, open.doubt)
}

fn newest_plain(copies: &[Copy]) -> FxHashMap<ObjectIdentifier, usize> {
    let mut highest = FxHashMap::default();
    keep_highest(&mut highest, copies);
    let places = highest.into_iter().map(|(id, copy)| (id, copy.offset));
    places.collect()
}

fn plain_dict<'a>(
    data: &'a [u8],
    newest: &FxHashMap<ObjectIdentifier, usize>,
    id: ObjectIdentifier,
) -> Option<Dict<'a>> {
    let offset = *newest.get(&id)?;
    let mut reader = Reader::new(&data[offset..]);
    reader
        .read_with_context::<IndirectObject<Dict<'_>>>(&ReaderContext::dummy())
        .map(|object| object.get())
}

fn in_readable(copies: &[Copy], at: usize) -> bool {
    copies
        .partition_point(|copy| copy.offset <= at)
        .checked_sub(1)
        .map(|index| &copies[index])
        .is_some_and(|copy| copy.readable && at < copy.past)
}

fn is_in(ranges: &[Range<usize>], at: usize) -> bool {
    let next = ranges.partition_point(|range| range.start <= at);
    next > 0 && at < ranges[next - 1].end
}

/// The trailers and cross-reference stream dictionaries outside what read.
#[derive(Debug, Clone)]
struct Trailer<'a> {
    offset: usize,
    dict: Dict<'a>,
    in_doubt: bool,
}

fn trailers<'a>(data: &'a [u8], copies: &[Copy], doubt: &[Range<usize>]) -> Vec<Trailer<'a>> {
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
                in_doubt: is_in(doubt, at),
            });
        }
    }
    for copy in copies
        .iter()
        .filter(|copy| copy.readable && copy.packed.is_none())
    {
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
                in_doubt: is_in(doubt, at),
            });
        }
    }
    found.sort_by_key(|trailer| trailer.offset);
    found
}

fn decryptor_from(
    encrypt: &Dict<'_>,
    trailer: &Dict<'_>,
    password: &[u8],
) -> Result<Option<Decryptor>, DecryptionError> {
    let id = trailer
        .get::<Array<'_>>(ID)
        .and_then(|a| a.flex_iter().next::<object::String<'_>>())
        .map(|id| id.to_vec())
        .unwrap_or_default();
    Decryptor::new(encrypt, &id, password).map(Some)
}

/// The decryptor a trailer asks for, resolving its encryption dictionary among the plain copies.
fn decryptor_for(
    trailer: &Trailer<'_>,
    data: &[u8],
    newest: &FxHashMap<ObjectIdentifier, usize>,
    password: &[u8],
) -> Result<Option<Decryptor>, DecryptionError> {
    let encrypt = match trailer.dict.get_raw::<Dict<'_>>(ENCRYPT) {
        None => return Ok(None),
        Some(MaybeRef::NotRef(dict)) => dict,
        Some(MaybeRef::Ref(reference)) => {
            let id = ObjectIdentifier::new(reference.obj_number, reference.gen_number);
            match plain_dict(data, newest, id) {
                Some(dict) => dict,
                None => return Ok(None),
            }
        }
    };
    decryptor_from(&encrypt, &trailer.dict, password)
}

fn is_object_stream(dict: &Dict<'_>) -> bool {
    dict.get::<Name<'_>>(TYPE).as_deref() == Some(b"ObjStm")
        || (dict.contains_key(N) && dict.contains_key(FIRST))
}

/// The file through the plain copies alone, with `decryptor` if any.
fn plain_xref(data: &PdfData, copies: &[Copy], decryptor: &Option<Decryptor>) -> XRef {
    let xref_map: XrefMap = newest_plain(copies)
        .into_iter()
        .map(|(id, offset)| (id, EntryType::Normal(offset)))
        .collect();
    XRef(Inner::Some(Arc::new(SomeRepr {
        data: Arc::new(Data::new(data.clone())),
        map: Arc::new(RwLock::new(MapRepr {
            xref_map,
            repaired: true,
            ..MapRepr::default()
        })),
        metadata: Arc::new(Metadata::default()),
        decryptor: decryptor.clone().map(Arc::new),
        has_ocgs: false,
        password: vec![],
        trailer_data: TrailerData::dummy(),
        before: Arc::default(),
    })))
}

/// The object stream at `copy`, decrypted and decoded, if it can be read.
fn unpack_one(data: &[u8], copy: &Copy, ctx: &ReaderContext<'_>) -> Option<ObjectStream> {
    let mut ctx = ctx.clone();
    ctx.set_obj_number(copy.id);
    let mut reader = Reader::new(&data[copy.offset..]);
    let stream = reader
        .read_with_context::<IndirectObject<Stream<'_>>>(&ctx)?
        .get();
    if !is_object_stream(stream.dict()) {
        return None;
    }
    ObjectStream::new(&stream)
}

/// The members of `stream_copy`, and whether its list of members cannot be read.
fn packed_copies(stream_copy: &Copy, stream: &ObjectStream) -> (Vec<Copy>, bool) {
    let Some(members) = &stream.members else {
        return (vec![], true);
    };
    let ctx = ReaderContext::dummy();
    let mut packed = vec![];
    for (index, (number, _)) in members.iter().enumerate() {
        let index = index as u32;
        let object = stream
            .get::<Object<'_>>(index, &ctx)
            .filter(|_| stream.obj_number(index) == Some(*number));
        let marks = match &object {
            Some(Object::Dict(dict)) => RootMarks::of(dict),
            _ => RootMarks::default(),
        };
        packed.push(Copy {
            id: ObjectIdentifier::new(*number, 0),
            offset: stream_copy.offset,
            past: stream_copy.past,
            readable: object.is_some(),
            is_open: false,
            packed: Some(Packed { index, marks }),
            in_doubt: stream_copy.in_doubt || stream_copy.is_open,
        });
    }
    (packed, false)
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

fn object_stream_dict<'a>(data: &'a [u8], copy: &Copy) -> Option<Dict<'a>> {
    stream_dict(data, copy.offset).filter(is_object_stream)
}

fn encrypt_key(trailer: &Trailer<'_>) -> Vec<u8> {
    match trailer.dict.get_raw::<Dict<'_>>(ENCRYPT) {
        None => vec![],
        Some(MaybeRef::Ref(reference)) => {
            let mut key = vec![b'R'];
            key.extend(reference.obj_number.to_be_bytes());
            key.extend(reference.gen_number.to_be_bytes());
            key
        }
        Some(MaybeRef::NotRef(dict)) => dict.data().to_vec(),
    }
}

fn unpack_pass(
    bytes: &[u8],
    data: &PdfData,
    plain: &[Copy],
    objstms: &[Copy],
    decryptor: &Option<Decryptor>,
    packed: &mut Vec<Copy>,
    unpacked: &mut FxHashSet<usize>,
) {
    let prelim = plain_xref(data, plain, decryptor);
    let ctx = ReaderContext::new(&prelim, false);
    for copy in objstms {
        if let Some(stream) = unpack_one(bytes, copy, &ctx) {
            let (members, unread) = packed_copies(copy, &stream);
            packed.extend(members);
            if !unread {
                unpacked.insert(copy.offset);
            }
        }
    }
}

/// Every copy in a file, and what reads of it, as a pure function of the file.
struct Scan<'a> {
    copies: Vec<Copy>,
    has_unread_streams: bool,
    input: Option<XRefInput<'a>>,
}

impl<'a> Scan<'a> {
    fn of(data: &'a PdfData, password: &[u8]) -> Result<Self, XRefError> {
        let bytes = data.as_ref();
        let (plain, doubt) = walk(bytes, &candidates(bytes));
        let found = trailers(bytes, &plain, &doubt);
        let newest = newest_plain(&plain);
        let encrypted = found.iter().any(|t| t.dict.contains_key(ENCRYPT));

        let mut unpacked: FxHashSet<usize> = FxHashSet::default();
        let mut packed: Vec<Copy> = vec![];
        let mut first_error: Option<DecryptionError> = None;
        // An error from a trailer outside doubt is the file's own; one in doubt may be another
        // file's, and counts only when no trailer outside doubt took a key at all.
        let mut sound_error = false;
        let mut saw_sound_trailer = false;
        let mut chosen: Option<Trailer<'a>> = None;
        // In doubt with its root: a sound catalog counts before it.
        let mut doubtful: Option<Trailer<'a>> = None;
        let mut fallback_trailer: Option<Trailer<'a>> = None;

        let objstms: Vec<Copy> = plain
            .iter()
            .filter(|copy| copy.readable && object_stream_dict(bytes, copy).is_some())
            .copied()
            .collect();
        let mut seen_keys: BTreeSet<Vec<u8>> = BTreeSet::new();
        let mut newest_readable: FxHashMap<ObjectIdentifier, Copy> = FxHashMap::default();
        keep_highest(&mut newest_readable, &plain);
        if !encrypted {
            seen_keys.insert(vec![]);
            unpack_pass(
                bytes,
                data,
                &plain,
                &objstms,
                &None,
                &mut packed,
                &mut unpacked,
            );
            keep_highest(&mut newest_readable, &packed);
        }

        let ordered: Vec<&Trailer<'_>> = found
            .iter()
            .rev()
            .filter(|trailer| !trailer.in_doubt)
            .chain(found.iter().rev().filter(|trailer| trailer.in_doubt))
            .collect();
        for trailer in ordered {
            let decryptor = match decryptor_for(trailer, bytes, &newest, password) {
                Ok(decryptor) => decryptor,
                Err(error) => {
                    sound_error |= !trailer.in_doubt;
                    first_error.get_or_insert(error);
                    continue;
                }
            };
            saw_sound_trailer |= !trailer.in_doubt;
            // The last trailer of a linearized file names no root and no key.
            if fallback_trailer.is_none() && trailer.dict.contains_key(ROOT) {
                fallback_trailer = Some(trailer.clone());
            }
            let packed_before = packed.len();
            let key = decryptor.as_ref().map(|_| encrypt_key(trailer));
            if seen_keys.insert(key.unwrap_or_default()) {
                unpack_pass(
                    bytes,
                    data,
                    &plain,
                    &objstms,
                    &decryptor,
                    &mut packed,
                    &mut unpacked,
                );
            }
            keep_highest(&mut newest_readable, &packed[packed_before..]);
            let (root_ok, root_in_doubt) = match trailer.dict.get_raw::<Dict<'_>>(ROOT) {
                Some(MaybeRef::NotRef(dict)) => (dict.contains_key(PAGES), true),
                Some(MaybeRef::Ref(reference)) => {
                    let id = ObjectIdentifier::new(reference.obj_number, reference.gen_number);
                    let root = newest_readable
                        .get(&id)
                        .filter(|copy| copy.root_marks(bytes).has_pages);
                    (root.is_some(), root.is_none_or(|copy| copy.in_doubt))
                }
                None => (false, true),
            };
            if root_ok && trailer.in_doubt && root_in_doubt {
                doubtful.get_or_insert_with(|| trailer.clone());
            } else if root_ok {
                chosen = Some(trailer.clone());
                break;
            }
        }

        if chosen.is_none()
            && (sound_error || !saw_sound_trailer)
            && let Some(error) = first_error
        {
            return Err(XRefError::Encryption(error));
        }

        let mut copies = plain.clone();
        copies.extend(packed.iter().copied());
        copies.sort_by_key(|copy| copy.offset);

        let has_unread_streams = plain
            .iter()
            .filter(|copy| copy.readable && object_stream_dict(bytes, copy).is_some())
            .any(|copy| !unpacked.contains(&copy.offset));

        let is_catalog = |copy: &Copy| copy.readable && copy.root_marks(bytes).is_catalog;
        let last_catalog = if chosen.is_none() {
            copies
                .iter()
                .filter(|copy| is_catalog(copy))
                .max_by_key(|copy| copy.rank())
        } else {
            None
        };
        if last_catalog.is_none_or(|copy| copy.in_doubt) {
            chosen = chosen.or(doubtful);
        }
        let input = match (&chosen, last_catalog, &fallback_trailer) {
            (Some(trailer), _, _) => Some(XRefInput::TrailerDictData(trailer.dict.data())),
            (None, Some(catalog), _) => Some(XRefInput::RootRef(catalog.id)),
            (None, None, Some(trailer)) => Some(XRefInput::TrailerDictData(trailer.dict.data())),
            (None, None, None) => None,
        };

        Ok(Self {
            copies,
            has_unread_streams,
            input,
        })
    }

    fn into_map(self) -> (MapRepr, Option<XRefInput<'a>>) {
        let mut highest = FxHashMap::default();
        keep_highest(&mut highest, &self.copies);
        let mut lost = BTreeMap::new();
        let mut headers = vec![];
        for copy in &self.copies {
            if copy.readable && copy.packed.is_none() {
                headers.push((copy.offset, copy.id));
            }
            let is_lost = highest.get(&copy.id).is_none_or(|counts| {
                counts.in_doubt && !copy.in_doubt
                    || copy.offset > counts.offset && (!copy.readable || !counts.in_doubt)
            });
            if is_lost {
                lost.insert(copy.id, copy.entry());
            }
        }
        let xref_map: XrefMap = highest
            .iter()
            .map(|(id, copy)| (*id, copy.entry()))
            .collect();
        let map = MapRepr {
            xref_map,
            repaired: true,
            lost,
            has_unread_streams: self.has_unread_streams,
            headers,
            ..MapRepr::default()
        };
        (map, self.input)
    }
}

const DUMMY_XREF: XRef = XRef(Inner::Dummy);

/// An xref table.
#[derive(Debug, Clone)]
pub struct XRef(Inner);

impl XRef {
    fn new(
        data: PdfData,
        map: MapRepr,
        input: XRefInput<'_>,
        password: &[u8],
    ) -> Result<Self, XRefError> {
        // The trailer can only be resolved once the xref exists.
        let trailer_data = TrailerData::dummy();

        let mut xref = Self(Inner::Some(Arc::new(SomeRepr {
            data: Arc::new(Data::new(data)),
            map: Arc::new(RwLock::new(map)),
            decryptor: None,
            has_ocgs: false,
            metadata: Arc::new(Metadata::default()),
            trailer_data,
            password: password.to_vec(),
            before: Arc::default(),
        })));

        // Read the trailer twice so the catalog can be in an encrypted object stream.

        let mut decryptor = {
            match input {
                XRefInput::TrailerDictData(trailer_dict_data) => {
                    let mut r = Reader::new(trailer_dict_data);

                    let trailer_dict = r
                        .read_with_context::<Dict<'_>>(&ReaderContext::new(&xref, false))
                        .ok_or(XRefError::Unknown)?;

                    get_decryptor(&trailer_dict, password)?
                }
                XRefInput::RootRef(_) => None,
            }
        };

        match &mut xref.0 {
            Inner::Dummy => unreachable!(),
            Inner::Some(r) => {
                let mutable = Arc::make_mut(r);
                mutable.decryptor = decryptor.clone().map(Arc::new);
            }
        }

        let (trailer_data, has_ocgs, metadata) = match input {
            XRefInput::TrailerDictData(trailer_dict_data) => {
                let mut r = Reader::new(trailer_dict_data);

                let trailer_dict = r
                    .read_with_context::<Dict<'_>>(&ReaderContext::new(&xref, false))
                    .ok_or(XRefError::Unknown)?;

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

    pub(crate) fn dummy() -> &'static Self {
        &DUMMY_XREF
    }

    pub(crate) fn len(&self) -> usize {
        match &self.0 {
            Inner::Dummy => 0,
            Inner::Some(r) => r.map.get().xref_map.len(),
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

    /// Whether the table was rebuilt from the objects in the file.
    pub fn is_rebuilt(&self) -> bool {
        match &self.0 {
            Inner::Dummy => false,
            Inner::Some(r) => r.map.get().repaired,
        }
    }

    /// Whether the object can't be read though the file lists it, or may list it in an object
    /// stream that can't be read. An object that the file doesn't list, or lists as free, is null.
    pub fn may_have_lost(&self, id: ObjectIdentifier) -> bool {
        let Inner::Some(r) = &self.0 else {
            return false;
        };
        // Reading the object may repair the table.
        if self.get::<Object<'_>>(id).is_some() {
            return false;
        }

        let map = r.map.get();
        map.xref_map.contains_key(&id)
            || map.lost.contains_key(&id)
            // Object streams hold objects of generation 0 only.
            || (id.gen_number == 0 && map.has_unread_streams)
    }

    /// The bytes of an object in an object stream, unless the next object's offset is damaged or
    /// its bytes could be the rest of an array in this one.
    pub fn packed_object_data(&self, id: ObjectIdentifier) -> Option<&[u8]> {
        let Inner::Some(repr) = &self.0 else {
            return None;
        };
        let entry = *repr.map.get().xref_map.get(&id)?;
        let ctx = ReaderContext::new(self, false);
        let (stream, index) = match entry {
            EntryType::Normal(_) => return None,
            EntryType::ObjStream(stream, index) => {
                let read = || self.get_with(ObjectIdentifier::new(stream, 0), &ctx);
                let key = ObjectStreamKey::Number(stream);
                (repr.data.object_stream(key, read)?, index)
            }
            EntryType::StreamCopy(offset, index) => (repr.data.stream_copy(offset, &ctx)?, index),
        };
        (stream.obj_number(index)? == id.obj_number).then(|| stream.member_data(index))?
    }

    /// Where each object the file lists is, whether or not it can be read. `None` if an object
    /// stream can't be read, as it may list others.
    pub fn object_places(&self) -> Option<Vec<(ObjectIdentifier, ObjectPlace)>> {
        let Inner::Some(r) = &self.0 else {
            return None;
        };
        let map = r.map.get();
        if map.has_unread_streams {
            return None;
        }

        let mut streams = FxHashMap::default();
        for (id, entry) in &map.xref_map {
            if let EntryType::Normal(offset) = entry
                && id.gen_number == 0
            {
                streams.insert(*offset, id.obj_number);
            }
        }
        let place = |entry: &EntryType| match *entry {
            EntryType::Normal(offset) => ObjectPlace::Offset(offset),
            EntryType::ObjStream(stream, index) => ObjectPlace::Packed { stream, index },
            EntryType::StreamCopy(offset, index) => match streams.get(&offset) {
                Some(&stream) => ObjectPlace::Packed { stream, index },
                None => ObjectPlace::Replaced,
            },
        };
        let lost = map.lost.iter();
        let lost = lost.filter(|(id, _)| !map.xref_map.contains_key(id));

        Some(
            map.xref_map
                .iter()
                .chain(lost)
                .map(|(id, entry)| (*id, place(entry)))
                .collect(),
        )
    }

    /// Whether a repair of the table gave the object other bytes than it had before.
    pub fn is_replaced(&self, id: ObjectIdentifier) -> bool {
        let Some(before) = self.before_repair() else {
            return false;
        };
        let Some(old) = before.get::<Object<'_>>(id) else {
            return false;
        };
        let may_differ = before.entry(id) != self.entry(id)
            || match &old {
                // A length that was damaged could not be read without the repair.
                Object::Stream(stream) => !stream
                    .dict()
                    .get_ref(LENGTH)
                    .is_some_and(|length| before.may_have_lost(length.into())),
                _ => false,
            };
        may_differ && self.get::<Object<'_>>(id) != Some(old)
    }

    /// Where the object was before a repair of the table, if it can be read there.
    pub fn place_before_repair(&self, id: ObjectIdentifier) -> Option<ObjectPlace> {
        let before = self.before_repair()?;
        before.get::<Object<'_>>(id)?;
        match before.entry(id)? {
            EntryType::Normal(offset) => Some(ObjectPlace::Offset(offset)),
            EntryType::ObjStream(stream, index) => Some(ObjectPlace::Packed { stream, index }),
            EntryType::StreamCopy(..) => None,
        }
    }

    fn before_repair(&self) -> Option<&Self> {
        match &self.0 {
            Inner::Dummy => None,
            Inner::Some(r) => r.before.get(),
        }
    }

    fn entry(&self, id: ObjectIdentifier) -> Option<EntryType> {
        match &self.0 {
            Inner::Dummy => None,
            Inner::Some(r) => r.map.get().xref_map.get(&id).copied(),
        }
    }

    /// The object, if it is the one at `index` in the object stream at `offset`.
    fn packed_at(&self, offset: usize, index: u32, id: ObjectIdentifier) -> Option<Object<'_>> {
        let members = self.members_at(offset)?;
        let mut ctx = ReaderContext::new(self, false);
        ctx.set_obj_number(id);
        ctx.parent_chain_push(id);
        (members.obj_number(index)? == id.obj_number).then(|| members.get(index, &ctx))?
    }

    fn members_at(&self, offset: usize) -> Option<&ObjectStream> {
        let Inner::Some(repr) = &self.0 else {
            return None;
        };
        let ctx = ReaderContext::new(self, false);
        repr.data.stream_copy(offset, &ctx)
    }

    pub(crate) fn objects(&self) -> impl IntoIterator<Item = Object<'_>> + '_ {
        match &self.0 {
            Inner::Dummy => unimplemented!(),
            Inner::Some(r) => {
                let locked = r.map.get();
                let mut elements = locked
                    .xref_map
                    .iter()
                    .map(|(id, e)| {
                        let offset = match e {
                            EntryType::Normal(o) => (*o, 0),
                            EntryType::StreamCopy(o, index) => (*o, *index),
                            EntryType::ObjStream(id, index) => {
                                if let Some(EntryType::Normal(offset)) =
                                    locked.xref_map.get(&ObjectIdentifier::new(*id, 0))
                                {
                                    (*offset, *index)
                                } else {
                                    (usize::MAX, 0)
                                }
                            }
                        };

                        (*id, offset)
                    })
                    .collect::<Vec<_>>();

                elements.sort_by_key(|e1| e1.1);

                let mut iter = elements.into_iter();

                iter::from_fn(move || {
                    for next in iter.by_ref() {
                        if let Some(obj) = self.get_with(next.0, &ReaderContext::new(self, false)) {
                            return Some(obj);
                        } else {
                            continue;
                        }
                    }

                    None
                })
            }
        }
    }

    pub(crate) fn repair(&self) {
        let Inner::Some(r) = &self.0 else {
            unreachable!();
        };

        let mut locked = r.map.put();
        if locked.repaired {
            return;
        }

        let (mut map, _) = fallback_xref_map(r.data.get(), &r.password).unwrap_or_default();
        let scanned = core::mem::take(&mut map.headers);
        let reader_at = |offset, len| {
            let data = r.data.get().as_ref().get(offset..)?;
            Some(Reader::new(&data[..data.len().min(len)]))
        };
        let table = &locked.xref_map;

        // The scan misses a header that follows `endobj` directly or an unclosed dictionary. Many
        // entries can lead into one long number, so only a short header is read.
        const MAX_HEADER_LEN: usize = 64;
        let scanned_at = |offset| {
            let at = scanned.binary_search_by_key(&offset, |(at, _)| *at).ok()?;
            Some(scanned[at].1)
        };
        let header_at = |offset| {
            scanned_at(offset).or_else(|| {
                reader_at(offset, MAX_HEADER_LEN)?.read_without_context::<ObjectIdentifier>()
            })
        };
        let is_readable = |offset| {
            scanned_at(offset).is_some()
                || reader_at(offset, usize::MAX)
                    .is_some_and(|mut r| r.skip::<IndirectObject<Object<'_>>>(false).is_some())
        };

        // A header with the number of an object that the table has elsewhere is a wrong one.
        // Many entries can lead to one, so each object is read once per header.
        let mut wrong_headers = BTreeMap::<_, Vec<_>>::new();
        for (id, entry) in table {
            if let EntryType::Normal(offset) = *entry
                && let Some(header) = header_at(offset)
                && header != *id
            {
                wrong_headers.entry(header).or_default().push((*id, offset));
            }
        }
        let put_right = |map: &mut MapRepr, header, own, entries: &[(ObjectIdentifier, usize)]| {
            for (id, offset) in entries {
                let entry = EntryType::Normal(*offset);
                if own == entry {
                    continue;
                }
                if map.xref_map.get(&header) == Some(&entry) {
                    map.xref_map.insert(header, own);
                }
                // The key of an encrypted object depends on its number.
                if r.decryptor.is_none() && !map.xref_map.contains_key(id) {
                    map.xref_map.insert(*id, entry);
                    map.misnumbered.insert(*offset);
                }
            }
        };

        let mut packed = vec![];
        for (header, entries) in &wrong_headers {
            match table.get(header) {
                Some(own @ EntryType::Normal(at)) => {
                    if header_at(*at) == Some(*header) && is_readable(*at) {
                        put_right(&mut map, *header, *own, entries);
                    }
                }
                Some(EntryType::ObjStream(stream, index)) => {
                    let stream = ObjectIdentifier::new(*stream, 0);
                    if let Some(EntryType::Normal(at)) = table.get(&stream)
                        && header_at(*at) == Some(stream)
                    {
                        packed.push((*header, *at, *index, entries));
                    }
                }
                _ => {}
            }
        }
        if !packed.is_empty() {
            // The table is locked, so object streams are read through a copy of it.
            let mut known = map.clone();
            for (id, entry) in table {
                if matches!(entry, EntryType::Normal(_)) {
                    known.xref_map.entry(*id).or_insert(*entry);
                }
            }
            let copy = r.with_map(known);
            let mut unpacks = BTreeMap::new();
            for (header, at, index, entries) in packed {
                if *unpacks
                    .entry(at)
                    .or_insert_with(|| copy.members_at(at).is_some())
                    && copy.packed_at(at, index, header).is_some()
                {
                    let own = EntryType::StreamCopy(at, index);
                    put_right(&mut map, header, own, entries);
                }
            }
        }

        for (id, entry) in &locked.xref_map {
            if !map.xref_map.contains_key(id) {
                map.lost.entry(*id).or_insert(*entry);
            }
        }
        let _ = r.before.set(r.with_map(MapRepr {
            xref_map: core::mem::take(&mut locked.xref_map),
            repaired: true,
            ..MapRepr::default()
        }));
        *locked = map;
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
        let Inner::Some(repr) = &self.0 else {
            return None;
        };

        // The flag must describe the map this entry came from.
        let (entry, was_repaired, is_misnumbered) = {
            let locked = repr.map.get();
            let entry = *locked.xref_map.get(&id)?;
            let is_misnumbered =
                matches!(&entry, EntryType::Normal(at) if locked.misnumbered.contains(at));
            (entry, locked.repaired, is_misnumbered)
        };

        let mut r = Reader::new(repr.data.get().as_ref());
        let caller_ctx = ctx;
        let mut ctx = ctx.clone();
        ctx.set_obj_number(id);
        ctx.set_in_content_stream(false);

        match entry {
            EntryType::Normal(offset) => {
                ctx.set_in_object_stream(false);
                r.jump(offset);

                if let Some(object) = r.read_with_context::<IndirectObject<T>>(&ctx) {
                    if object.id() == &id || is_misnumbered {
                        return Some(object.get());
                    }
                } else {
                    // A valid object of another type needs no repair.
                    if r.skip::<IndirectObject<Object<'_>>>(false).is_some() {
                        return None;
                    }
                };

                self.repair_and_get(id, caller_ctx, was_repaired)
            }
            EntryType::ObjStream(obj_stram_gen_num, index) => {
                let obj_stream_id = ObjectIdentifier::new(obj_stram_gen_num, 0);

                if obj_stream_id == id || ctx.parent_chain_contains(&id) {
                    return None;
                }

                if !matches!(
                    repr.map.get().xref_map.get(&obj_stream_id),
                    Some(EntryType::Normal(_))
                ) {
                    return None;
                }

                ctx.parent_chain_push(id);

                let object_stream = repr
                    .data
                    .object_stream(ObjectStreamKey::Number(obj_stram_gen_num), || {
                        self.get_with(obj_stream_id, &ctx)
                    });

                // Reading the stream may have repaired the table.
                if !was_repaired && self.is_rebuilt() {
                    return self.get_with(id, caller_ctx);
                }

                let object_stream = object_stream?;

                if object_stream.obj_number(index) == Some(id.obj_number) {
                    return object_stream.get(index, &ctx);
                }

                self.repair_and_get(id, caller_ctx, was_repaired)
            }
            EntryType::StreamCopy(offset, index) => {
                if ctx.parent_chain_contains(&id) {
                    return None;
                }

                ctx.set_in_object_stream(false);
                ctx.parent_chain_push(id);

                repr.data.stream_copy(offset, &ctx)?.get(index, &ctx)
            }
        }
    }

    fn repair_and_get<'a, T>(
        &'a self,
        id: ObjectIdentifier,
        ctx: &ReaderContext<'a>,
        was_repaired: bool,
    ) -> Option<T>
    where
        T: ObjectLike<'a>,
    {
        if was_repaired {
            None
        } else {
            self.repair();

            self.get_with::<T>(id, ctx)
        }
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
    /// The offset of one copy of an object stream and the index in it, as found by a repair.
    StreamCopy(usize, u32),
}

type XrefMap = FxHashMap<ObjectIdentifier, EntryType>;

#[derive(Debug, Default, Clone)]
struct MapRepr {
    xref_map: XrefMap,
    repaired: bool,
    /// Objects that a repair found listed, but not in a form that can be read, and where.
    lost: BTreeMap<ObjectIdentifier, EntryType>,
    has_unread_streams: bool,
    /// Offsets where a repair kept an object whose header has the number of another.
    misnumbered: BTreeSet<usize>,
    /// Where a scan of the file found an object that parses, for the repair only.
    headers: Vec<(usize, ObjectIdentifier)>,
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
    map: Arc<RwLock<MapRepr>>,
    metadata: Arc<Metadata>,
    decryptor: Option<Arc<Decryptor>>,
    has_ocgs: bool,
    password: Vec<u8>,
    trailer_data: TrailerData,
    /// The table from before a repair, to read what the file had then.
    before: Arc<OnceLock<XRef>>,
}

impl SomeRepr {
    /// The same file through another table, with its own object streams.
    fn with_map(&self, map: MapRepr) -> XRef {
        XRef(Inner::Some(Arc::new(Self {
            data: Arc::new(Data::new(self.data.get().clone())),
            map: Arc::new(RwLock::new(map)),
            before: Arc::default(),
            ..self.clone()
        })))
    }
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

        let used = data[17] == b'n';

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

/// The objects that the tables list, for tables read from the newest to the oldest.
struct Listed<'a> {
    map: &'a mut XrefMap,
    /// A bit for each object number that has its row.
    numbers: Vec<u64>,
}

impl<'a> Listed<'a> {
    fn new(map: &'a mut XrefMap) -> Self {
        Self {
            map,
            numbers: vec![],
        }
    }

    /// Lists an object, unless its number already has a row, whatever the generation.
    fn add(&mut self, id: ObjectIdentifier, entry: EntryType, budget: &mut Budget) -> Option<()> {
        if id.obj_number > budget.number {
            budget.work = None;
            return None;
        }

        let number = id.obj_number as usize;
        let (word, bit) = (number / 64, 1 << (number % 64));
        if word >= self.numbers.len() {
            self.numbers.resize(word + 1, 0);
        }
        if self.numbers[word] & bit == 0 {
            self.numbers[word] |= bit;
            self.map.insert(id, entry);
        }
        if self.map.len() > budget.objects {
            budget.work = None;
        }
        budget.work.map(drop)
    }
}

fn populate_xref_impl<'a>(
    data: &'a [u8],
    pos: usize,
    xref_map: &mut XrefMap,
) -> Result<&'a [u8], XRefError> {
    let mut budget = Budget::new(data.len());
    let trailer = populate_xref_chain(data, pos, xref_map, &mut budget);
    trailer.ok_or(match budget.work {
        Some(_) => XRefError::Unknown,
        None => XRefError::TooLarge,
    })
}

fn populate_xref_chain<'a>(
    data: &'a [u8],
    pos: usize,
    xref_map: &mut XrefMap,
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
        if found.insert(start) {
            sections.push(start);
        }

        // In hybrid files, `XRefStm` entries override `Prev` ones. The `Prev` of that stream has
        // no meaning.
        if !is_stream && let Some(pos) = position(&trailer, XREF_STM)? {
            let start = section_start(data, pos, budget)?;
            if found.insert(start) {
                sections.push(start);
            }
        }
        next = position(&trailer, PREV)?;
    }

    let mut listed = Listed::new(xref_map);
    for start in sections {
        let mut reader = Reader::new(data);
        reader.jump(start);
        if is_xref_stream(&reader) {
            populate_from_xref_stream(&mut reader, &mut listed, budget)?;
        } else {
            populate_from_xref_table(&mut reader, &mut listed, budget)?;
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

/// The trailer of a section, and whether it is an xref stream.
fn read_section<'a>(data: &'a [u8], start: usize, budget: &mut Budget) -> Option<(Dict<'a>, bool)> {
    let mut reader = Reader::new(data);
    reader.jump(start);
    let is_stream = is_xref_stream(&reader);
    let trailer = if is_stream {
        let stream =
            reader.read_with_context::<IndirectObject<Stream<'_>>>(&ReaderContext::dummy())?;
        stream.get().dict().clone()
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
            }
        }
    }

    Some(())
}

fn populate_from_xref_stream(
    reader: &mut Reader<'_>,
    listed: &mut Listed<'_>,
    budget: &mut Budget,
) -> Option<()> {
    let stream = reader
        .read_with_context::<IndirectObject<Stream<'_>>>(&ReaderContext::dummy())?
        .get();

    let size = stream.dict().get::<u32>(SIZE)?;

    let [f1_len, f2_len, f3_len] = stream.dict().get::<[u8; 3]>(W)?;

    if f2_len == 0 || f2_len > size_of::<u64>() as u8 {
        return None;
    }

    let xref_data = budget.decode(&stream)?;
    let mut xref_reader = Reader::new(xref_data.as_ref());

    if let Some(arr) = stream.dict().get::<Array<'_>>(INDEX) {
        let iter = arr.iter::<(u32, u32)>();

        for (start, num_elements) in iter {
            xref_stream_subsection(
                &mut xref_reader,
                start,
                num_elements,
                f1_len,
                f2_len,
                f3_len,
                listed,
                budget,
            )?;
        }
    } else {
        xref_stream_subsection(
            &mut xref_reader,
            0,
            size,
            f1_len,
            f2_len,
            f3_len,
            listed,
            budget,
        )?;
    }

    Some(())
}

fn xref_stream_num(data: &[u8]) -> Option<u32> {
    Some(match data.len() {
        0 => return None,
        1 => u8::from_be(data[0]) as u32,
        2 => u16::from_be_bytes(data[0..2].try_into().ok()?) as u32,
        3 => u32::from_be_bytes([0, data[0], data[1], data[2]]),
        4 => u32::from_be_bytes(data[0..4].try_into().ok()?),
        8 => {
            if let Ok(num) = u32::try_from(u64::from_be_bytes(data[0..8].try_into().ok()?)) {
                return Some(num);
            } else {
                return None;
            }
        }
        _n => {
            return None;
        }
    })
}

fn xref_stream_subsection<'a>(
    xref_reader: &mut Reader<'a>,
    start: u32,
    num_elements: u32,
    f1_len: u8,
    f2_len: u8,
    f3_len: u8,
    listed: &mut Listed<'_>,
    budget: &mut Budget,
) -> Option<()> {
    let row_len = u64::from(f1_len) + u64::from(f2_len) + u64::from(f3_len);

    for i in 0..num_elements {
        budget.take(Budget::ROW.saturating_sub(row_len))?;

        let f_type = if f1_len == 0 {
            1
        } else {
            // TODO: Support a first-field width other than 1.
            xref_reader.read_bytes(1)?[0]
        };

        let obj_number = start.checked_add(i)?;

        match f_type {
            0 => {
                xref_reader.skip_bytes(f2_len as usize + f3_len as usize)?;
            }
            1 => {
                let offset = if f2_len > 0 {
                    let data = xref_reader.read_bytes(f2_len as usize)?;
                    xref_stream_num(data)?
                } else {
                    0
                };

                let gen_number = if f3_len > 0 {
                    let data = xref_reader.read_bytes(f3_len as usize)?;
                    xref_stream_num(data)?
                } else {
                    0
                };

                listed.add(
                    ObjectIdentifier::new(obj_number, gen_number as i32),
                    EntryType::Normal(offset as usize),
                    budget,
                )?;
            }
            2 => {
                let obj_stream_number = {
                    let data = xref_reader.read_bytes(f2_len as usize)?;
                    xref_stream_num(data)?
                };
                let gen_number = 0;
                let index = if f3_len > 0 {
                    let data = xref_reader.read_bytes(f3_len as usize)?;
                    xref_stream_num(data)?
                } else {
                    0
                };

                listed.add(
                    ObjectIdentifier::new(obj_number, gen_number),
                    EntryType::ObjStream(obj_stream_number, index),
                    budget,
                )?;
            }
            _ => {
                return None;
            }
        }
    }

    Some(())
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

fn get_decryptor(trailer_dict: &Dict<'_>, password: &[u8]) -> Result<Option<Decryptor>, XRefError> {
    let Some(encryption_dict) = trailer_dict.get::<Dict<'_>>(ENCRYPT) else {
        return Ok(None);
    };

    decryptor_from(&encryption_dict, trailer_dict, password).map_err(XRefError::Encryption)
}

pub(crate) struct ObjectStream {
    data: Vec<u8>,
    /// `None` if the list of members cannot be read.
    members: Option<Vec<(u32, Option<Range<usize>>)>>,
}

impl ObjectStream {
    pub(crate) fn new(stream: &Stream<'_>) -> Option<Self> {
        let data = stream.decoded_data().ok()?.into_owned();
        let members = Self::read_members(stream, &data);

        Some(Self { data, members })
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
        Some(self.members.as_ref()?.get(index as usize)?.0)
    }

    fn get<'a, T>(&'a self, index: u32, ctx: &ReaderContext<'a>) -> Option<T>
    where
        T: ObjectLike<'a>,
    {
        let range = self.members.as_ref()?.get(index as usize)?.1.clone()?;
        let mut r = Reader::new(&self.data[range]);

        let mut ctx = ctx.clone();
        ctx.set_in_object_stream(true);

        r.read_with_context::<T>(&ctx)
    }

    fn member_data(&self, index: u32) -> Option<&[u8]> {
        let members = self.members.as_ref()?;
        let index = index as usize;
        if let Some((_, next)) = members.get(index + 1)
            && may_continue_array(&self.data[next.clone()?])
        {
            return None;
        }
        Some(&self.data[members.get(index)?.1.clone()?])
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
    use alloc::format;
    use alloc::string::{String, ToString};

    fn object_stream(count: usize, header: &str, body: &str) -> ObjectStream {
        let first = header.len();
        let len = first + body.len();
        let data = format!(
            "<< /N {count} /First {first} /Length {len} >> stream\n{header}{body}\nendstream"
        );
        let stream = Reader::new(data.as_bytes())
            .read_indirect::<Stream<'_>>(&ReaderContext::dummy())
            .unwrap();
        ObjectStream::new(&stream).unwrap()
    }

    #[test]
    fn object_stream_header_ends_at_first() {
        let objects = object_stream(2, "1 0 ", "2 4 42");
        assert!(objects.obj_number(1).is_none());
    }

    #[test]
    fn object_stream_member_ends_at_next_start() {
        let objects = object_stream(2, "1 0 2 3 ", "(a 42)");
        let ctx = ReaderContext::dummy();
        assert!(objects.get::<object::String<'_>>(0, &ctx).is_none());
        assert_eq!(objects.get::<u32>(1, &ctx), Some(42));
    }

    #[test]
    fn object_stream_duplicate_and_empty_slots() {
        let objects = object_stream(4, "1 0 2 0 3 2 4 4 ", "11  42");
        let ctx = ReaderContext::dummy();
        assert_eq!(objects.get::<u32>(0, &ctx), Some(11));
        assert!(objects.get::<Object<'_>>(1, &ctx).is_none());
        assert!(objects.get::<Object<'_>>(2, &ctx).is_none());
        assert_eq!(objects.get::<u32>(3, &ctx), Some(42));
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
            let objects = object_stream(count, header, body);
            assert_eq!(
                objects.member_data(0),
                expected.map(str::as_bytes),
                "{header}{body:.20}"
            );
        }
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

        let mut xref_map = FxHashMap::default();
        let xref_pos = find_last_xref_pos(pdf.as_ref()).unwrap();
        let _result = populate_xref_impl(pdf.as_ref(), xref_pos, &mut xref_map);
    }

    #[test]
    fn find_last_xref_uses_last_startxref() {
        let pdf = b"%PDF-1.0\nstartxref\n5\n%%EOF\nstartxref\n42\n%%EOF";
        assert_eq!(find_last_xref_pos(pdf), Some(42));
    }

    #[test]
    fn repair_reads_the_later_copy_of_an_object_stream() {
        let copy = |count: &str, body: &str| {
            let header = "3 0 4 3 ";
            let first = header.len();
            let len = first + body.len();
            format!(
                "5 0 obj\n<< /Type /ObjStm /N {count} /First {first} /Length {len} >>\nstream\n\
                 {header}{body}\nendstream\nendobj\n"
            )
        };
        // The table points at an old stream, then at an old count of the later one.
        for (count, stream, before) in [("2", 2, 31), ("7 0 R", 3, 32)] {
            let mut pdf = "%PDF-1.7\n".to_string();
            let mut offsets = vec![];
            for object in [
                "1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n",
                "2 0 obj\n<< /Type /Pages /Kids [] /Count 0 >>\nendobj\n",
                &copy("2", "31 41"),
                &copy(count, "32 42"),
                "6 0 obj\n61\nendobj\n",
                "7 0 obj\n1\nendobj\n",
                "7 0 obj\n2\nendobj\n",
            ] {
                offsets.push(pdf.len());
                pdf.push_str(object);
            }
            let trailer = b"<< /Root 1 0 R >>";
            pdf.push_str("trailer\n<< /Root 1 0 R >>\n");

            let id = |number| ObjectIdentifier::new(number, 0);
            let xref_map = [
                (id(1), EntryType::Normal(offsets[0])),
                (id(2), EntryType::Normal(offsets[1])),
                (id(3), EntryType::ObjStream(5, 0)),
                (id(4), EntryType::ObjStream(5, 1)),
                (id(5), EntryType::Normal(offsets[stream])),
                (id(6), EntryType::Normal(offsets[4] + 1)),
                (id(7), EntryType::Normal(offsets[5])),
            ]
            .into_iter()
            .collect();
            let map = MapRepr {
                xref_map,
                ..MapRepr::default()
            };
            let input = XRefInput::TrailerDictData(trailer);
            let xref = XRef::new(pdf.into_bytes().into(), map, input, b"").unwrap();

            assert_eq!(xref.get::<u32>(id(3)), Some(before));
            assert_eq!(xref.get::<u32>(id(6)), Some(61));
            assert!(xref.is_rebuilt());
            assert_eq!(xref.get::<u32>(id(3)), Some(32));
            assert_eq!(xref.get::<u32>(id(4)), Some(42), "/N {count}");
        }
    }

    #[test]
    fn repair_keeps_what_the_later_copy_of_an_object_stream_cannot_give() {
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
            for read_first in [false, true] {
                // The table finds the first copy, the later one, or neither.
                for table in 0..3 {
                    let mut pdf = "%PDF-1.7\n".to_string();
                    let mut offsets = vec![];
                    for (number, body) in [
                        (1, "<< /Type /Catalog /Pages 2 0 R >>"),
                        (2, "<< /Type /Pages /Kids [] /Count 0 >>"),
                        (5, &early),
                        (5, &later),
                        (6, "61"),
                    ] {
                        offsets.push(pdf.len());
                        pdf.push_str(&format!("{number} 0 obj\n{body}\nendobj\n"));
                    }
                    pdf.push_str("trailer\n<< /Root 1 0 R >>\n");

                    let id = |number| ObjectIdentifier::new(number, 0);
                    let map = MapRepr {
                        xref_map: [
                            (id(1), EntryType::Normal(offsets[0])),
                            (id(2), EntryType::Normal(offsets[1])),
                            (id(3), EntryType::ObjStream(5, 0)),
                            (id(4), EntryType::ObjStream(5, 1)),
                            (id(5), EntryType::Normal([offsets[2], offsets[3], 0][table])),
                            (id(6), EntryType::Normal(offsets[4] + 1)),
                        ]
                        .into_iter()
                        .collect(),
                        ..MapRepr::default()
                    };
                    let input = XRefInput::TrailerDictData(b"<< /Root 1 0 R >>");
                    let xref = XRef::new(pdf.into_bytes().into(), map, input, b"").unwrap();
                    let read = |number| {
                        let text = xref.get::<object::String<'_>>(id(number))?;
                        Some(core::str::from_utf8(&text).unwrap().to_string())
                    };

                    if read_first {
                        let _ = (read(3), read(4));
                    }
                    assert_eq!(xref.get::<u32>(id(6)), Some(61));
                    assert!(xref.is_rebuilt());
                    let case = format!("{name}, table {table}, read first: {read_first}");
                    assert_eq!(
                        [read(3), read(4)],
                        expected.map(|t| Some(t.into())),
                        "{case}"
                    );
                    assert_eq!(
                        xref.packed_object_data(id(4)),
                        Some(format!("({})", expected[1]).as_bytes()),
                        "{case}"
                    );
                    assert_eq!(xref.may_have_lost(id(9)), may_have_lost, "{case}");
                    assert!(!xref.may_have_lost(id(4)), "{case}");
                    let places = xref.object_places();
                    let place = places.map(|places| {
                        let four = places.iter().find(|(object, _)| *object == id(4));
                        four.unwrap().1
                    });
                    let expected = match (name, expected[1]) {
                        ("undecodable", _) => None,
                        (_, "4a") => Some(ObjectPlace::Replaced),
                        _ => Some(ObjectPlace::Packed {
                            stream: 5,
                            index: 1,
                        }),
                    };
                    assert_eq!(place, expected, "{case}");
                }
            }
        }
    }

    #[test]
    fn a_repair_goes_by_the_table_where_a_header_has_the_number_of_another_object() {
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
            let xref = repaired(&objects.concat());
            let id = |number| ObjectIdentifier::new(number, 0);

            let found = [3, 4].map(|number| xref.get::<u32>(id(number)).unwrap_or(0));
            assert_eq!(found, read, "{name}");
            assert!(xref.get::<Dict<'_>>(id(1)).is_some(), "{name}");
            let replaced = [1, 3, 4].map(|number| xref.is_replaced(id(number)));
            assert_eq!(replaced, [false, read[0] == 0, false], "{name}");
        }
    }

    const CATALOG: &str = "1@1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n";

    /// `4@` marks where the table has object 4. Objects 1 and 3 are in stream 5 if it has none.
    fn repaired(objects: &str) -> XRef {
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
        let xref = damaged(pdf, entries);
        assert_eq!(xref.get::<u32>(ObjectIdentifier::new(6, 0)), Some(61));
        assert!(xref.is_rebuilt());
        xref
    }

    #[test]
    fn a_repair_tells_what_changed_through_an_object_that_a_stream_refers_to() {
        let packed = |dict: &str, data: &str| {
            format!("5@5 0 obj\n<< /Type /ObjStm {dict} >>\nstream\n{data}\nendstream\nendobj\n")
        };
        let plain = |data: &str| {
            format!("3@3 0 obj\n<< /Length 7 0 R >>\nstream\n{data}\nendstream\nendobj\n")
        };
        let first = packed("/N 1 /First 7 0 R /Length 9", "3 0 31 32");
        let count = packed("/N 7 0 R /First 4 /Length 6", "3 0 31");
        let filter = packed("/N 1 /First 4 /Length 13 /Filter 7 0 R", "332030203331>");
        let two_ends = plain("abc\nendstream xyz");
        // What object 7 was, what its later copy is, and which objects changed.
        for (name, object, old, new, changed) in [
            (
                "where the first object starts",
                &first,
                "4",
                "7",
                &[3, 7][..],
            ),
            ("the number of objects", &count, "1", "0", &[3, 7]),
            ("the filter", &filter, "/ASCIIHexDecode", "null", &[3, 7]),
            ("the length", &two_ends, "3", "17", &[3, 7]),
            ("the same value", &first, "4", "4", &[]),
            // Reading the length before the repair would have caused it.
            ("a damaged length", &plain("abc "), "(", "4", &[]),
        ] {
            let xref = repaired(&format!(
                "{CATALOG}{object}7@7 0 obj\n{old}\nendobj\n7 0 obj\n{new}\nendobj\n"
            ));
            let is_changed = |number: &u32| xref.is_replaced(ObjectIdentifier::new(*number, 0));
            assert_eq!(
                (1..8).filter(is_changed).collect::<Vec<_>>(),
                changed,
                "{name}"
            );
        }
    }

    #[test]
    fn a_repair_parses_an_object_once_however_many_entries_lead_to_it() {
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
            let xref = damaged([start, own, wrong].concat(), entries);
            let started = std::time::Instant::now();
            xref.repair();
            assert!(started.elapsed().as_secs() < 5, "{name}");
            let three = xref.get::<Array<'_>>(ObjectIdentifier::new(3, 0)).unwrap();
            assert_eq!(three.raw_iter().count() == 1, own == small, "{name}");
        }
    }

    #[test]
    fn a_repair_goes_by_the_table_in_an_encrypted_file() {
        let data = std::fs::read("../tests/pdfs/custom/catalog-in-objstm-aes.pdf").unwrap();
        // The catalog and object 8 are in an object stream.
        for (header, wrong, number) in [
            ("\n13 0 obj", "\n11 0 obj", 11),
            ("\n7 0 obj", "\n8 0 obj", 8),
        ] {
            let id = ObjectIdentifier::new(number, 0);
            let mut data = data.clone();
            let at = find_needle(&data, header.as_bytes()).unwrap();
            let sound = root_xref(data.clone().into(), b"").unwrap();
            data[at..at + wrong.len()].copy_from_slice(wrong.as_bytes());
            let xref = root_xref(data.into(), b"").unwrap();
            xref.repair();
            assert!(sound.get::<Dict<'_>>(id).is_some());
            assert_eq!(xref.get::<Dict<'_>>(id), sound.get::<Dict<'_>>(id));
            assert!(!xref.is_replaced(id));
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

    fn lost_of(objects: &str) -> BTreeMap<ObjectIdentifier, EntryType> {
        let data = PdfData::from(
            format!("%PDF-1.7\n{objects}trailer\n<< /Size 99 /Root 1 0 R >>\n").into_bytes(),
        );
        fallback_xref_map(&data, b"").unwrap().0.lost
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
        let found: Vec<_> = candidates(data)
            .iter()
            .map(|header| header.id.obj_number)
            .collect();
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
        let (copies, _) = walk(data, &candidates(data));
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
                (9, true),
                (5, true),
                (5, true),
                (4, false),
                (10, true),
            ]
        );
    }

    #[test]
    fn a_scan_makes_the_decryptor_before_the_root() {
        let data = std::fs::read("../tests/pdfs/custom/catalog-in-objstm-aes.pdf").unwrap();
        let (copies, doubt) = walk(&data, &candidates(&data));
        let found = trailers(&data, &copies, &doubt);
        let newest = found.last().unwrap();
        assert!(newest.dict.contains_key(ENCRYPT));
        assert!(
            decryptor_for(newest, &data, &newest_plain(&copies), b"")
                .unwrap()
                .is_some()
        );

        let plain = format!("{SCAN_HEAD}trailer\n<< /Size 99 /Root 1 0 R >>\n").into_bytes();
        let (copies, doubt) = walk(&plain, &candidates(&plain));
        let found = trailers(&plain, &copies, &doubt);
        assert_eq!(found.len(), 1);
        assert!(
            decryptor_for(&found[0], &plain, &newest_plain(&copies), b"")
                .unwrap()
                .is_none()
        );
    }

    #[test]
    fn a_scan_unpacks_an_encrypted_object_stream_with_its_decryptor() {
        let data = std::fs::read("../tests/pdfs/custom/catalog-in-objstm-aes.pdf").unwrap();
        let (copies, doubt) = walk(&data, &candidates(&data));
        let found = trailers(&data, &copies, &doubt);
        let decryptor =
            decryptor_for(found.last().unwrap(), &data, &newest_plain(&copies), b"").unwrap();
        let pdf_data = PdfData::from(data.clone());
        let prelim = plain_xref(&pdf_data, &copies, &decryptor);
        let ctx = ReaderContext::new(&prelim, false);
        let plain_prelim = plain_xref(&pdf_data, &copies, &None);
        let plain_ctx = ReaderContext::new(&plain_prelim, false);
        let streams: Vec<_> = copies
            .iter()
            .filter(|copy| copy.readable)
            .filter(|copy| unpack_one(&data, copy, &ctx).is_some())
            .collect();
        assert!(!streams.is_empty());
        let member_ctx = ReaderContext::dummy();
        let catalog = streams.iter().any(|copy| {
            let stream = unpack_one(&data, copy, &ctx).unwrap();
            let (packed, unread) = packed_copies(copy, &stream);
            !unread
                && packed.iter().any(|member| {
                    member.readable
                        && stream
                            .get::<Dict<'_>>(member.packed.unwrap().index, &member_ctx)
                            .is_some_and(|dict| dict.contains_key(PAGES))
                })
        });
        assert!(catalog);
        assert!(streams.iter().all(|copy| {
            unpack_one(&data, copy, &plain_ctx)
                .is_none_or(|stream| packed_copies(copy, &stream).0.iter().all(|m| !m.readable))
        }));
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
    fn a_scan_keeps_an_older_copy_when_the_newer_cannot_be_read() {
        let objects = format!("{SCAN_HEAD}4 0 obj\n41\nendobj\n4 0 obj\n<< /A [1 >>\nendobj\n");
        let pdf = scanned(&objects);
        let id = ObjectIdentifier::new(4, 0);
        assert_eq!(pdf.xref().get::<u32>(id), Some(41));
        let data = PdfData::from(
            format!("%PDF-1.7\n{objects}trailer\n<< /Size 99 /Root 1 0 R >>\n").into_bytes(),
        );
        let (map, _) = fallback_xref_map(&data, b"").unwrap();
        assert!(map.lost.contains_key(&id));
        let first = objects.find("4 0 obj").unwrap() + "%PDF-1.7\n".len();
        assert_eq!(map.xref_map.get(&id), Some(&EntryType::Normal(first)));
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
            assert_eq!(lost_of(&objects).get(&id), Some(&EntryType::Normal(at)));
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
        assert_eq!(
            crate::pdf::Pdf::new(outer).unwrap().pages().len(),
            1
        );
        // With no trailer outside doubt at all, the doubtful key stands: refuse.
        let alone = format!("%PDF-1.7\n{SCAN_HEAD}{stream}");
        assert!(matches!(
            crate::pdf::Pdf::new(alone.into_bytes()),
            Err(crate::pdf::LoadPdfError::Decryption(DecryptionError::PasswordProtected))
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
    fn a_scan_loses_an_object_that_begins_with_garbage() {
        let objects = format!("{SCAN_HEAD}12 0 obj ]\nendobj\n");
        let data = PdfData::from(
            format!("%PDF-1.7\n{objects}trailer\n<< /Size 99 /Root 1 0 R >>\n").into_bytes(),
        );
        let (map, _) = fallback_xref_map(&data, b"").unwrap();
        let id = ObjectIdentifier::new(12, 0);
        assert!(map.lost.contains_key(&id));
        assert!(!map.xref_map.contains_key(&id));
    }

    #[test]
    fn a_scan_loses_a_newer_copy_that_begins_with_garbage() {
        let pdf = scanned(&format!(
            "{SCAN_HEAD}4 0 obj\n41\nendobj\n4 0 obj ]\nendobj\n"
        ));
        let id = ObjectIdentifier::new(4, 0);
        assert_eq!(pdf.xref().get::<u32>(id), Some(41));
        let objects = format!("{SCAN_HEAD}4 0 obj\n41\nendobj\n4 0 obj ]\nendobj\n");
        let data = PdfData::from(
            format!("%PDF-1.7\n{objects}trailer\n<< /Size 99 /Root 1 0 R >>\n").into_bytes(),
        );
        let (map, _) = fallback_xref_map(&data, b"").unwrap();
        assert!(map.lost.contains_key(&id));
    }

    #[test]
    fn a_scan_does_not_take_a_header_quoted_in_a_comment() {
        let pdf = scanned(&format!(
            "{SCAN_HEAD}4 0 obj\n<< /A % 5 0 obj\n99 >>\nendobj\n5 0 obj\n55\nendobj\n"
        ));
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(5, 0)), Some(55));
    }

    #[test]
    fn a_scan_loses_an_empty_object_and_keeps_the_older_copy() {
        let objects = format!("{SCAN_HEAD}4 0 obj endobj\n");
        let data = PdfData::from(
            format!("%PDF-1.7\n{objects}trailer\n<< /Size 99 /Root 1 0 R >>\n").into_bytes(),
        );
        let (map, _) = fallback_xref_map(&data, b"").unwrap();
        let id = ObjectIdentifier::new(4, 0);
        assert!(map.lost.contains_key(&id));
        assert!(!map.xref_map.contains_key(&id));

        let pdf = scanned(&format!("{SCAN_HEAD}4 0 obj\n41\nendobj\n4 0 obj endobj\n"));
        assert_eq!(pdf.xref().get::<u32>(id), Some(41));
        let objects = format!("{SCAN_HEAD}4 0 obj\n41\nendobj\n4 0 obj endobj\n");
        let data = PdfData::from(
            format!("%PDF-1.7\n{objects}trailer\n<< /Size 99 /Root 1 0 R >>\n").into_bytes(),
        );
        let (map, _) = fallback_xref_map(&data, b"").unwrap();
        assert!(map.lost.contains_key(&id));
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
        let found = candidates(b"%PDF-1.7\nx4 0 obj\n44\nendobj\n");
        assert!(found.is_empty());
    }

    #[test]
    fn a_repair_tells_which_objects_have_other_bytes_and_where_they_were() {
        let packed = |body: &str| {
            format!(
                "5 0 obj\n<< /Type /ObjStm /N 2 /First 8 /Length {} >>\nstream\n7 0 8 3 {body}\n\
                 endstream\nendobj\n",
                8 + body.len()
            )
        };
        let mut pdf = "%PDF-1.7\n".to_string();
        let mut offsets = vec![];
        for object in [
            "1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n",
            "2 0 obj\n<< /Type /Pages /Kids [] /Count 0 >>\nendobj\n",
            "3 0 obj\n[1]\nendobj\n",
            "4 0 obj\n[1]\nendobj\n",
            &packed("71 81"),
            "9 x obj\n90\nendobj\n",
            "6 0 obj\n61\nendobj\n",
            "3 0 obj\n[2]\nendobj\n",
            "4 0 obj\n[1]\nendobj\n",
            &packed("72 81"),
            "9 0 obj\n91\nendobj\n",
        ] {
            offsets.push(pdf.len());
            pdf.push_str(object);
        }
        let xref = damaged(
            pdf,
            [
                (1, EntryType::Normal(offsets[0])),
                (2, EntryType::Normal(offsets[1])),
                (3, EntryType::Normal(offsets[2])),
                (4, EntryType::Normal(offsets[3])),
                (5, EntryType::Normal(offsets[4])),
                (6, EntryType::Normal(offsets[6] + 1)),
                (7, EntryType::ObjStream(5, 0)),
                (8, EntryType::ObjStream(5, 1)),
                (9, EntryType::Normal(offsets[5])),
            ],
        );
        let id = |number| ObjectIdentifier::new(number, 0);
        let replaced = || (1..10).filter(|number| xref.is_replaced(id(*number)));
        assert_eq!(replaced().next(), None);

        assert_eq!(xref.get::<u32>(id(6)), Some(61));
        assert!(xref.is_rebuilt());
        assert_eq!(replaced().collect::<Vec<_>>(), [3, 5, 7]);
        let packed = |index| Some(ObjectPlace::Packed { stream: 5, index });
        assert_eq!(
            [3, 4, 5, 6, 7, 8, 9].map(|number| xref.place_before_repair(id(number))),
            [
                Some(ObjectPlace::Offset(offsets[2])),
                Some(ObjectPlace::Offset(offsets[3])),
                Some(ObjectPlace::Offset(offsets[4])),
                None,
                packed(0),
                packed(1),
                None,
            ]
        );
    }

    fn damaged(pdf: String, entries: impl IntoIterator<Item = (u32, EntryType)>) -> XRef {
        let map = MapRepr {
            xref_map: entries
                .into_iter()
                .map(|(number, entry)| (ObjectIdentifier::new(number, 0), entry))
                .collect(),
            ..MapRepr::default()
        };
        let input = XRefInput::TrailerDictData(b"<< /Root 1 0 R >>");
        XRef::new(pdf.into_bytes().into(), map, input, b"").unwrap()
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

        let id = |number| ObjectIdentifier::new(number, 0);
        let mut xref_map: XrefMap = [
            (id(1), EntryType::Normal(offsets[0])),
            (id(2), EntryType::Normal(offsets[1])),
            (id(3), EntryType::Normal(offsets[2])),
            (id(4), EntryType::ObjStream(3, 0)),
            (id(5), EntryType::ObjStream(3, 1)),
            (id(6), EntryType::Normal(offsets[3])),
        ]
        .into_iter()
        .collect();
        let read = |xref_map: &XrefMap| {
            let map = MapRepr {
                xref_map: xref_map.clone(),
                ..MapRepr::default()
            };
            let input = XRefInput::TrailerDictData(b"<< /Root 1 0 R >>");
            XRef::new(pdf.clone().into_bytes().into(), map, input, b"").unwrap()
        };
        let lost = |xref: &XRef| -> Vec<u32> {
            let lost = (1..12).filter(|&number| xref.may_have_lost(id(number)));
            lost.collect()
        };

        let xref = read(&xref_map);
        assert_eq!(lost(&xref), [5]);
        assert!(!xref.is_rebuilt());

        // Object 8 is listed but nowhere in the file.
        xref_map.insert(id(7), EntryType::Normal(offsets[4]));
        xref_map.insert(id(8), EntryType::Normal(offsets[4]));
        let xref = read(&xref_map);
        assert_eq!(lost(&xref), [5, 7, 8]);
        assert!(xref.is_rebuilt());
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
        let data = pdf.clone().into_bytes().into();
        let (map, _) = fallback_xref_map(&data, b"").unwrap();
        assert!(map.lost.into_keys().eq([id(5), id(6), id(7)]));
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
            1,
            1,
            0,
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
                let xref = fallback(pdf, b"").unwrap().unwrap();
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
            let read = populate_xref_chain(pdf.as_ref(), pos, &mut XrefMap::default(), &mut budget);
            assert!(read.is_none() && budget.work.is_none(), "{name}");
        }
    }
}
