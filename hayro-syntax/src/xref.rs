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
use crate::sync::{Arc, FxHashMap, OnceLock, RwLock, RwLockExt};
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
    let (trailer, sections) = populate_xref_impl(data.as_ref(), xref_pos, &mut xref_map)?;

    XRef::new(
        data.clone(),
        MapRepr {
            xref_map,
            sections,
            ..MapRepr::default()
        },
        XRefInput::TrailerDictData(trailer),
        password,
    )
}

pub(crate) fn fallback(data: PdfData, password: &[u8]) -> Option<XRef> {
    let (mut map, xref_input) = fallback_xref_map(&data, password);
    map.headers = vec![];

    if let Some(xref_input) = xref_input {
        XRef::new(data.clone(), map, xref_input, password).ok()
    } else {
        None
    }
}

fn fallback_xref_map<'a>(data: &'a PdfData, password: &[u8]) -> (MapRepr, Option<XRefInput<'a>>) {
    match Scan::of(data.as_ref(), password) {
        Ok(scan) => scan.into_map(),
        Err(_) => (MapRepr::default(), None),
    }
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
    if from + gen_from > 0
        && before[from + gen_from - 1].is_ascii_digit()
    {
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
    if from + num_from > 0
        && before[from + num_from - 1].is_ascii_digit()
    {
        return None;
    }
    let text = |range: Range<usize>| core::str::from_utf8(&window[range]).ok();
    let generation: i32 = text(gen_from..gen_to)?.parse().ok()?;
    let number: u32 = text(num_from..num_to)?.parse().ok()?;
    Some((ObjectIdentifier::new(number, generation), from + num_from))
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
                || matches!(b, b'-' | b'+' | b'.' | b'/' | b'<' | b'[' | b'(' | b't' | b'f' | b'n')
        }
        None => false,
    }
}

/// Every header the file shows, in file order.
fn candidates(data: &[u8]) -> Vec<(ObjectIdentifier, usize)> {
    let mut found = vec![];
    let mut pos = 0;
    while let Some(at) = find_needle(&data[pos..], b"obj") {
        let at = pos + at;
        pos = at + 1;
        if let Some((id, start)) = header_before(&data[..at])
            && at_line_start(&data[..start])
            && value_starts(&data[at + 3..])
        {
            found.push((id, start));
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
    packed: Option<u32>,
}

/// How far the object at `offset` reads, if it reads.
fn read_plain(
    data: &[u8],
    offset: usize,
    id: ObjectIdentifier,
    all: &[(ObjectIdentifier, usize)],
) -> Option<usize> {
    let ctx = ReaderContext::dummy();
    let mut reader = Reader::new(&data[offset..]);
    let object = reader.read_with_context::<IndirectObject<Object<'_>>>(&ctx)?;
    if object.id() != &id {
        return None;
    }
    match object.get() {
        Object::Stream(stream) => stream_object_end(data, offset, &stream, all),
        _ => Some(offset + reader.offset),
    }
}

fn stream_length(
    dict: &Dict<'_>,
    data: &[u8],
    all: &[(ObjectIdentifier, usize)],
) -> Option<usize> {
    let reference = dict.get_ref(LENGTH)?;
    let id = ObjectIdentifier::new(reference.obj_number, reference.gen_number);
    let (_, at) = all.iter().rev().find(|(candidate, _)| *candidate == id)?;
    let mut reader = Reader::new(&data[*at..]);
    reader
        .read_with_context::<IndirectObject<usize>>(&ReaderContext::dummy())
        .map(|object| object.get())
}

fn stream_object_end(
    data: &[u8],
    offset: usize,
    stream: &Stream<'_>,
    all: &[(ObjectIdentifier, usize)],
) -> Option<usize> {
    let mut reader = Reader::new(&data[offset..]);
    reader.read_without_context::<ObjectIdentifier>()?;
    reader.skip_white_spaces_and_comments();
    let value = offset + reader.offset;
    let mut reader = Reader::new(&data[value..]);
    reader.read_with_context::<Dict<'_>>(&ReaderContext::dummy())?;
    reader.skip_white_spaces_and_comments();
    reader.forward_tag(b"stream")?;
    while matches!(reader.peek_byte(), Some(b' ' | b'\t')) {
        reader.read_byte();
    }
    if reader.forward_tag(b"\r\n").is_none()
        && reader.forward_tag(b"\n").is_none()
        && reader.forward_tag(b"\r").is_none()
    {
        return None;
    }
    let start = value + reader.offset;
    let length = stream_length(stream.dict(), data, all)
        .or_else(|| stream.dict().get::<usize>(LENGTH));
    if let Some(length) = length {
        let mut at = start + length;
        while data.get(at).is_some_and(|b| is_white_space_character(*b)) {
            at += 1;
        }
        if data[at..].starts_with(b"endstream") {
            return Some(at + b"endstream".len());
        }
    }
    let at = find_needle(&data[start..], b"endstream")?;
    Some(start + at + b"endstream".len())
}

/// Every copy in file order, with the ones inside a readable object dropped.
fn walk(data: &[u8], found: &[(ObjectIdentifier, usize)]) -> Vec<Copy> {
    let mut copies = vec![];
    let mut owned = 0;
    for &(id, offset) in found {
        if offset < owned {
            continue;
        }
        match read_plain(data, offset, id, found) {
            Some(mut past) => {
                let mut at = past;
                while data.get(at).is_some_and(|b| is_white_space_character(*b)) {
                    at += 1;
                }
                if data[at..].starts_with(b"endobj") {
                    past = at + b"endobj".len();
                }
                owned = past;
                copies.push(Copy {
                    id,
                    offset,
                    past,
                    readable: true,
                    packed: None,
                });
            }
            None => copies.push(Copy {
                id,
                offset,
                past: offset,
                readable: false,
                packed: None,
            }),
        }
    }
    copies
}

#[derive(Debug, Clone)]
struct Trailer<'a> {
    offset: usize,
    dict: Dict<'a>,
}

fn plain_dict<'a>(data: &'a [u8], copies: &[Copy], id: ObjectIdentifier) -> Option<Dict<'a>> {
    let copy = copies
        .iter()
        .rev()
        .find(|copy| copy.readable && copy.packed.is_none() && copy.id == id)?;
    let mut reader = Reader::new(&data[copy.offset..]);
    reader
        .read_with_context::<IndirectObject<Dict<'_>>>(&ReaderContext::dummy())
        .map(|object| object.get())
}

/// The trailers and cross-reference stream dictionaries outside what read.
fn trailers<'a>(data: &'a [u8], copies: &[Copy]) -> Vec<Trailer<'a>> {
    let mut found = vec![];
    let mut pos = 0;
    while let Some(at) = find_needle(&data[pos..], b"trailer") {
        let at = pos + at;
        pos = at + 1;
        let inside = copies
            .iter()
            .any(|copy| copy.readable && copy.offset <= at && at < copy.past);
        if inside {
            continue;
        }
        let mut reader = Reader::new(&data[at + b"trailer".len()..]);
        reader.skip_white_spaces_and_comments();
        if let Some(dict) = reader.read_with_context::<Dict<'_>>(&ReaderContext::dummy()) {
            found.push(Trailer { offset: at, dict });
        }
    }
    for copy in copies.iter().filter(|copy| copy.readable && copy.packed.is_none()) {
        let mut reader = Reader::new(&data[copy.offset..]);
        if let Some(stream) = reader
            .read_with_context::<IndirectObject<Stream<'_>>>(&ReaderContext::dummy())
            .map(|object| object.get())
            && stream.dict().get::<Name<'_>>(TYPE).as_deref() == Some(b"XRef")
        {
            found.push(Trailer {
                offset: copy.offset,
                dict: stream.dict().clone(),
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
    copies: &[Copy],
    password: &[u8],
) -> Result<Option<Decryptor>, DecryptionError> {
    let encrypt = match trailer.dict.get_raw::<Dict<'_>>(ENCRYPT) {
        None => return Ok(None),
        Some(MaybeRef::NotRef(dict)) => dict,
        Some(MaybeRef::Ref(reference)) => {
            let id = ObjectIdentifier::new(reference.obj_number, reference.gen_number);
            match plain_dict(data, copies, id) {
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

/// The object stream at `copy`, decrypted and decoded, if it can be read.
fn unpack_one(data: &[u8], copy: &Copy, decryptor: Option<&Decryptor>) -> Option<ObjectStream> {
    let mut reader = Reader::new(&data[copy.offset..]);
    let stream = reader
        .read_with_context::<IndirectObject<Stream<'_>>>(&ReaderContext::dummy())?
        .get();
    if !is_object_stream(stream.dict()) {
        return None;
    }
    let raw = stream.raw_data().into_owned();
    let decrypted = match decryptor {
        None => raw,
        Some(decryptor) => decryptor.decrypt(copy.id, &raw, DecryptionTarget::Stream)?,
    };
    let plain = Stream::new(&decrypted, stream.dict().clone());
    ObjectStream::new(&plain)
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
        let readable = stream.obj_number(index) == Some(*number)
            && stream.get::<Object<'_>>(index, &ctx).is_some();
        packed.push(Copy {
            id: ObjectIdentifier::new(*number, 0),
            offset: stream_copy.offset,
            past: stream_copy.past,
            readable,
            packed: Some(index),
        });
    }
    (packed, false)
}

fn object_stream_dict<'a>(data: &'a [u8], copy: &Copy) -> Option<Dict<'a>> {
    let mut reader = Reader::new(&data[copy.offset..]);
    let stream = reader
        .read_with_context::<IndirectObject<Stream<'_>>>(&ReaderContext::dummy())?
        .get();
    is_object_stream(stream.dict()).then(|| stream.dict().clone())
}

fn copy_dict_is(
    data: &[u8],
    copy: &Copy,
    streams: &FxHashMap<usize, ObjectStream>,
    ask: impl Fn(&Dict<'_>) -> bool,
) -> bool {
    match copy.packed {
        Some(index) => streams
            .get(&copy.offset)
            .and_then(|stream| stream.get::<Dict<'_>>(index, &ReaderContext::dummy()))
            .is_some_and(|dict| ask(&dict)),
        None => {
            let mut reader = Reader::new(&data[copy.offset..]);
            reader
                .read_with_context::<IndirectObject<Dict<'_>>>(&ReaderContext::dummy())
                .map(|object| object.get())
                .is_some_and(|dict| ask(&dict))
        }
    }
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

/// Every copy in a file, and what reads of it, as a pure function of the file.
struct Scan<'a> {
    copies: Vec<Copy>,
    has_unread_streams: bool,
    input: Option<XRefInput<'a>>,
}

impl<'a> Scan<'a> {
    fn of(data: &'a [u8], password: &[u8]) -> Result<Self, XRefError> {
        let plain = walk(data, &candidates(data));
        let found = trailers(data, &plain);
        let encrypted = found.iter().any(|t| t.dict.contains_key(ENCRYPT));

        let mut streams: FxHashMap<usize, ObjectStream> = FxHashMap::default();
        let mut packed: Vec<Copy> = vec![];
        let mut attempted: BTreeSet<(usize, Vec<u8>)> = BTreeSet::new();
        let mut first_error: Option<DecryptionError> = None;
        let mut chosen: Option<Trailer<'a>> = None;
        let mut fallback_trailer: Option<Trailer<'a>> = None;

        for trailer in found.iter().rev() {
            let decryptor = match decryptor_for(trailer, data, &plain, password) {
                Ok(decryptor) => decryptor,
                Err(error) => {
                    if first_error.is_none() {
                        first_error = Some(error);
                    }
                    continue;
                }
            };
            if fallback_trailer.is_none() {
                fallback_trailer = Some(trailer.clone());
            }
            let key = encrypt_key(trailer);
            for copy in plain
                .iter()
                .filter(|copy| copy.readable && object_stream_dict(data, copy).is_some())
            {
                if !attempted.insert((copy.offset, key.clone())) {
                    continue;
                }
                match unpack_one(data, copy, decryptor.as_ref()) {
                    Some(stream) => {
                        let (members, unread) = packed_copies(copy, &stream);
                        packed.extend(members);
                        if !unread {
                            streams.entry(copy.offset).or_insert(stream);
                        }
                    }
                    None => {}
                }
            }
            let mut copies = plain.clone();
            copies.extend(packed.iter().copied());
            copies.sort_by_key(|copy| copy.offset);
            let root_ok = match trailer.dict.get_raw::<Dict<'_>>(ROOT) {
                Some(MaybeRef::NotRef(dict)) => dict.contains_key(PAGES),
                Some(MaybeRef::Ref(reference)) => {
                    let id = ObjectIdentifier::new(reference.obj_number, reference.gen_number);
                    copies
                        .iter()
                        .rev()
                        .find(|copy| copy.readable && copy.id == id)
                        .is_some_and(|copy| copy_dict_is(data, copy, &streams, |dict| dict.contains_key(PAGES)))
                }
                None => false,
            };
            if root_ok {
                chosen = Some(trailer.clone());
                break;
            }
        }

        if encrypted
            && fallback_trailer.is_none()
            && let Some(error) = first_error
        {
            return Err(XRefError::Encryption(error));
        }

        let mut copies = plain.clone();
        copies.extend(packed.iter().copied());
        copies.sort_by_key(|copy| copy.offset);

        let has_unread_streams = plain
            .iter()
            .filter(|copy| copy.readable && object_stream_dict(data, copy).is_some())
            .any(|copy| !streams.contains_key(&copy.offset));

        let last_catalog = copies.iter().rev().find(|copy| {
            copy.readable
                && copy_dict_is(data, copy, &streams, |dict| {
                    dict.get::<Name<'_>>(TYPE).as_deref() == Some(b"Catalog")
                })
        });
        let input = if let Some(trailer) = &chosen {
            Some(XRefInput::TrailerDictData(trailer.dict.data()))
        } else if let Some(catalog) = last_catalog {
            Some(XRefInput::RootRef(catalog.id))
        } else if let Some(trailer) = &fallback_trailer {
            Some(XRefInput::TrailerDictData(trailer.dict.data()))
        } else {
            None
        };

        Ok(Self {
            copies,
            has_unread_streams,
            input,
        })
    }

    fn into_map(self) -> (MapRepr, Option<XRefInput<'a>>) {
        let mut xref_map: XrefMap = FxHashMap::default();
        let mut lost = BTreeMap::new();
        let mut headers = vec![];
        for copy in &self.copies {
            let entry = match copy.packed {
                Some(index) => EntryType::StreamCopy(copy.offset, index),
                None => EntryType::Normal(copy.offset),
            };
            if copy.readable {
                xref_map.insert(copy.id, entry);
                if copy.packed.is_none() {
                    headers.push((copy.offset, copy.id));
                }
            }
            if !copy.readable {
                lost.insert(copy.id, entry);
            }
        }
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

    /// What the file has of the object, and the object if it can be read.
    pub fn look_up(&self, id: ObjectIdentifier) -> (Found, Option<Object<'_>>) {
        let Inner::Some(repr) = &self.0 else {
            return (Found::Nothing, None);
        };
        let (entry, lost, by_scan, may_be_unread) = {
            let map = repr.map.get();
            (
                map.xref_map.get(&id).copied(),
                map.lost.get(&id).copied(),
                map.repaired,
                // Object streams hold objects of generation 0 only.
                id.gen_number == 0 && map.has_unread_streams,
            )
        };

        let ctx = ReaderContext::new(self, false);
        let object = entry.and_then(|entry| self.read_at(id, entry, &ctx));
        let place = |entry| repr.map.get().place(entry, repr.data.get().as_ref());
        let found = match (entry.map(place), lost.map(place)) {
            (Some(place), lost) if object.is_some() && by_scan => Found::Scanned {
                place,
                newer_unread: lost.is_some(),
            },
            (Some(place), _) if object.is_some() => Found::Row(place),
            (Some(place), _) | (None, Some(place)) => Found::Lost(Some(place)),
            (None, None) if may_be_unread => Found::Lost(None),
            (None, None) => Found::Nothing,
        };
        (found, object)
    }

    /// What the file has of the object.
    pub fn find(&self, id: ObjectIdentifier) -> Found {
        self.look_up(id).0
    }

    /// Whether the file was opened by its table and every row leads to its object or to nothing.
    /// Reads every object.
    pub fn is_sound(&self) -> bool {
        let Inner::Some(repr) = &self.0 else {
            return false;
        };
        let ids: Vec<_> = {
            let map = repr.map.get();
            let data = repr.data.get().as_ref();
            // Numbers that such a section doesn't list are looked up in the whole file.
            let rows = &map.xref_map;
            if map.repaired
                || map
                    .sections
                    .iter()
                    .any(|section| section.misleads(data, rows))
            {
                return false;
            }
            map.xref_map.keys().copied().collect()
        };
        ids.into_iter()
            .all(|id| matches!(self.find(id), Found::Row(_) | Found::Nothing))
    }

    fn read_at<'a>(
        &'a self,
        id: ObjectIdentifier,
        entry: EntryType,
        ctx: &ReaderContext<'a>,
    ) -> Option<Object<'a>> {
        let Inner::Some(repr) = &self.0 else {
            return None;
        };
        let mut ctx = ctx.clone();
        ctx.set_obj_number(id);
        ctx.set_in_content_stream(false);
        ctx.set_in_object_stream(false);

        let (stream, index) = match entry {
            EntryType::Normal(offset) => {
                let mut r = Reader::new(repr.data.get().as_ref());
                r.jump(offset);
                let object = r.read_with_context::<IndirectObject<Object<'_>>>(&ctx)?;
                return (object.id() == &id).then(|| object.get());
            }
            _ if ctx.parent_chain_contains(&id) => return None,
            EntryType::ObjStream(number, index) => {
                let stream_id = ObjectIdentifier::new(number, 0);
                let at = repr.map.get().xref_map.get(&stream_id).copied()?;
                if stream_id == id || !matches!(at, EntryType::Normal(_)) {
                    return None;
                }
                ctx.parent_chain_push(id);
                let read = || self.read_at(stream_id, at, &ctx)?.into_stream();
                let key = ObjectStreamKey::Number(number);
                (repr.data.object_stream(key, read)?, index)
            }
            EntryType::StreamCopy(offset, index) => {
                ctx.parent_chain_push(id);
                (repr.data.stream_copy(offset, &ctx)?, index)
            }
        };
        (stream.obj_number(index)? == id.obj_number).then(|| stream.get(index, &ctx))?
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

        let place = |entry: &EntryType| map.place(*entry, r.data.get().as_ref());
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

        let (mut map, _) = fallback_xref_map(r.data.get(), &r.password);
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

/// What a file has of an object.
#[derive(Debug, PartialEq, Eq, Clone, Copy)]
pub enum Found {
    /// The object that its row in the table leads to.
    Row(ObjectPlace),
    /// A sound object with another number, as its row leads to that.
    Misnumbered(ObjectPlace),
    /// The newest copy that can be read, as its row leads elsewhere or the table can't be read.
    Scanned {
        /// Where the copy is.
        place: ObjectPlace,
        /// Whether a newer copy can't be read, or may be in an object stream that can't be.
        newer_unread: bool,
    },
    /// Null: it has no row, a free one, or one that leads to nothing.
    Nothing,
    /// An object that can't be read, or that may be in an object stream that can't be, and where
    /// it is if that is known.
    Lost(Option<ObjectPlace>),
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
    /// The sections that the rows are from, the newest first.
    sections: Vec<Section>,
    repaired: bool,
    /// Objects that a repair found listed, but not in a form that can be read, and where.
    lost: BTreeMap<ObjectIdentifier, EntryType>,
    has_unread_streams: bool,
    /// Offsets where a repair kept an object whose header has the number of another.
    misnumbered: BTreeSet<usize>,
    /// Where a scan of the file found an object that parses, for the repair only.
    headers: Vec<(usize, ObjectIdentifier)>,
}

impl MapRepr {
    fn place(&self, entry: EntryType, data: &[u8]) -> ObjectPlace {
        match entry {
            EntryType::Normal(offset) => ObjectPlace::Offset(offset),
            EntryType::ObjStream(stream, index) => ObjectPlace::Packed { stream, index },
            EntryType::StreamCopy(offset, index) => header_at(data, offset)
                .filter(|id| id.gen_number == 0)
                .filter(|id| self.xref_map.get(id) == Some(&EntryType::Normal(offset)))
                .map_or(ObjectPlace::Replaced, |id| ObjectPlace::Packed {
                    stream: id.obj_number,
                    index,
                }),
        }
    }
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
                match header_at(data, *offset) {
                    Some(header) if header.obj_number == id.obj_number => right += 1,
                    Some(header) if rows.get(&header) != Some(&EntryType::Normal(*offset)) => {
                        shifted += 1;
                    }
                    _ => {}
                }
            }
            shifted > right
        })
    }
}

/// The identifier of the object that starts at `offset`.
fn header_at(data: &[u8], offset: usize) -> Option<ObjectIdentifier> {
    // Many rows can lead into one long number.
    const MAX_LEN: usize = 64;
    let data = data.get(offset..)?;
    Reader::new(&data[..data.len().min(MAX_LEN)]).read_without_context::<ObjectIdentifier>()
}

/// The objects that the tables list, for tables read from the newest to the oldest.
struct Listed<'a> {
    map: &'a mut XrefMap,
    /// A bit for each object number that has its row.
    numbers: Vec<u64>,
    /// The numbers that rows without an object took, if they are noted.
    freed: Option<Vec<u32>>,
    sections: Vec<Section>,
}

impl<'a> Listed<'a> {
    fn new(map: &'a mut XrefMap) -> Self {
        Self {
            map,
            numbers: vec![],
            freed: None,
            sections: vec![],
        }
    }

    /// Whether the number had no row yet. From here on, it has.
    fn take(&mut self, number: u32) -> bool {
        let (word, bit) = (number as usize / 64, 1 << (number % 64));
        if word >= self.numbers.len() {
            self.numbers.resize(word + 1, 0);
        }
        let is_new = self.numbers[word] & bit == 0;
        self.numbers[word] |= bit;
        is_new
    }

    /// A row that says there is no object of this number, whatever older tables list.
    fn add_none(&mut self, number: u32, budget: &Budget) {
        if number <= budget.number
            && self.take(number)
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
            self.numbers[*number as usize / 64] &= !(1 << (number % 64));
        }
        self.add_section(data, stream, budget)?;
        for number in freed {
            self.take(number);
        }
        Some(())
    }

    fn add_section(&mut self, data: &[u8], start: usize, budget: &mut Budget) -> Option<()> {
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
        if id.obj_number > budget.number {
            budget.work = None;
            return None;
        }

        if let EntryType::Normal(offset) = entry
            && let Some(section) = self.sections.last_mut()
        {
            section.note(id, offset);
        }
        if self.take(id.obj_number) {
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
) -> Result<(&'a [u8], Vec<Section>), XRefError> {
    let mut budget = Budget::new(data.len());
    let read = populate_xref_chain(data, pos, xref_map, &mut budget);
    read.ok_or(match budget.work {
        Some(_) => XRefError::Unknown,
        None => XRefError::TooLarge,
    })
}

fn populate_xref_chain<'a>(
    data: &'a [u8],
    pos: usize,
    xref_map: &mut XrefMap,
    budget: &mut Budget,
) -> Option<(&'a [u8], Vec<Section>)> {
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

    let mut listed = Listed::new(xref_map);
    for (start, stream) in sections {
        match stream {
            Some(stream) => listed.add_hybrid(data, start, stream, budget)?,
            None => listed.add_section(data, start, budget)?,
        }
    }

    Some((newest?, listed.sections))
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
            } else {
                listed.add_none(obj_number, budget);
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
                [0, 41],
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
        let pdf = format!("%PDF-1.7\n{objects}trailer\n<< /Size 99 /Root 1 0 R >>\n");
        crate::pdf::Pdf::new(pdf.into_bytes()).unwrap()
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
            x4 0 obj\n44\nendobj\n5 0 obj garbage\nendobj\n";
        let found: Vec<_> = candidates(data)
            .iter()
            .map(|(id, _)| id.obj_number)
            .collect();
        assert_eq!(found, [1, 2, 3]);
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
            direct.len(),
            indirect.len()
        );
        let data = objects.as_bytes();
        let copies = walk(data, &candidates(data));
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
                (4, false),
                (10, true),
            ]
        );
    }

    #[test]
    fn a_scan_makes_the_decryptor_before_the_root() {
        let data = std::fs::read("../tests/pdfs/custom/catalog-in-objstm-aes.pdf").unwrap();
        let copies = walk(&data, &candidates(&data));
        let found = trailers(&data, &copies);
        let newest = found.last().unwrap();
        assert!(newest.dict.contains_key(ENCRYPT));
        assert!(decryptor_for(newest, &data, &copies, b"").unwrap().is_some());

        let plain = format!("{SCAN_HEAD}trailer\n<< /Size 99 /Root 1 0 R >>\n").into_bytes();
        let copies = walk(&plain, &candidates(&plain));
        let found = trailers(&plain, &copies);
        assert_eq!(found.len(), 1);
        assert!(decryptor_for(&found[0], &plain, &copies, b"").unwrap().is_none());
    }

    #[test]
    fn a_scan_unpacks_an_encrypted_object_stream_with_its_decryptor() {
        let data = std::fs::read("../tests/pdfs/custom/catalog-in-objstm-aes.pdf").unwrap();
        let copies = walk(&data, &candidates(&data));
        let found = trailers(&data, &copies);
        let decryptor = decryptor_for(found.last().unwrap(), &data, &copies, b"").unwrap();
        let streams: Vec<_> = copies
            .iter()
            .filter(|copy| copy.readable)
            .filter(|copy| unpack_one(&data, copy, decryptor.as_ref()).is_some())
            .collect();
        assert!(!streams.is_empty());
        let ctx = ReaderContext::dummy();
        let catalog = streams.iter().any(|copy| {
            let stream = unpack_one(&data, copy, decryptor.as_ref()).unwrap();
            let (packed, unread) = packed_copies(copy, &stream);
            !unread
                && packed.iter().any(|member| {
                    member.readable
                        && stream
                            .get::<Dict<'_>>(member.packed.unwrap(), &ctx)
                            .is_some_and(|dict| dict.contains_key(PAGES))
                })
        });
        assert!(catalog);
        assert!(streams
            .iter()
            .all(|copy| unpack_one(&data, copy, None)
                .is_none_or(|stream| packed_copies(copy, &stream).0.iter().all(|m| !m.readable))));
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
        let lead = data[found..].iter().take_while(|b| is_white_space_character(**b)).count();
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
            damaged[at..at + digits].copy_from_slice(format!("{damaged_at:0width$}", width = digits).as_bytes());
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
            direct.len(),
            indirect.len()
        );
        let pdf = scanned(&objects);
        assert_eq!(pdf.xref().get::<u32>(ObjectIdentifier::new(5, 0)), Some(55));
        let quoted = pdf.xref().get::<object::String<'_>>(ObjectIdentifier::new(4, 0)).unwrap();
        assert!(quoted.as_bytes().windows(7).any(|w| w == b"5 0 obj"));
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
        let data = PdfData::from(format!("%PDF-1.7\n{objects}trailer\n<< /Size 99 /Root 1 0 R >>\n").into_bytes());
        let (map, _) = fallback_xref_map(&data, b"");
        assert!(map.lost.contains_key(&id));
        let first = objects.find("4 0 obj").unwrap() + "%PDF-1.7\n".len();
        assert_eq!(map.xref_map.get(&id), Some(&EntryType::Normal(first)));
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
        let (map, _) = fallback_xref_map(&data, b"");
        assert!(map.lost.into_keys().eq([id(5), id(7)]));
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
                let xref = fallback(pdf, b"").unwrap();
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
        let map = repr.map.get();
        let data = repr.data.get().as_ref();
        map.sections
            .iter()
            .map(|section| section.misleads(data, &map.xref_map))
            .collect()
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
            let read = populate_xref_chain(pdf.as_ref(), pos, &mut XrefMap::default(), &mut budget);
            assert!(read.is_none() && budget.work.is_none(), "{name}");
        }
    }

    fn id(number: u32) -> ObjectIdentifier {
        ObjectIdentifier::new(number, 0)
    }

    fn copy_at(offset: usize) -> Found {
        Found::Scanned {
            place: ObjectPlace::Offset(offset),
            newer_unread: false,
        }
    }

    fn row(offset: usize) -> Found {
        Found::Row(ObjectPlace::Offset(offset))
    }

    fn opened(pdf: Vec<u8>, newest: usize) -> XRef {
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
            let open =
                || root_xref(data.clone(), b"").or_else(|_| fallback(data.clone(), b"").ok_or(()));
            let [first, forward, backward] = [(); 3].map(|()| open().unwrap());
            let mut places = first.object_places().unwrap();
            places.sort_by_key(|(id, place)| match place {
                ObjectPlace::Offset(offset) => (*offset, id.obj_number),
                _ => (usize::MAX, id.obj_number),
            });
            let ids: Vec<_> = places.into_iter().map(|(id, _)| id).collect();
            for id in &ids {
                forward.get::<Object<'_>>(*id);
            }
            for id in ids.iter().rev() {
                backward.get::<Object<'_>>(*id);
            }
            let highest = ids.iter().map(|id| id.obj_number).max().unwrap();
            for id in ids.into_iter().chain([id(highest + 1)]) {
                let alone = open().unwrap();
                let expected = alone.look_up(id);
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
        let xref = opened(pdf, table);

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
        let xref = opened(pdf, newest);
        for _ in 0..2 {
            for number in [6, 8, 9] {
                assert_eq!(xref.look_up(id(number)), (Found::Nothing, None), "{number}");
                assert_eq!(xref.get::<u32>(id(number)), None, "{number}");
                assert!(!xref.may_have_lost(id(number)), "{number}");
            }
            assert_eq!(numbers(&xref, [5, 7]), [Some(5), Some(7)]);
        }
    }

    /// Objects 1 to 5 with object 2 as the catalog, and a table with the number of its first row
    /// one too high, whose first row is free. Each number goes with the place of its object.
    fn shifted(rows: &[&str]) -> (Vec<u8>, Vec<(usize, usize)>, usize) {
        let mut pdf = b"%PDF-1.7\n".to_vec();
        let entries = vec![
            put(&mut pdf, 1, 10),
            put(&mut pdf, 2, "<< /Type /Catalog /Pages 3 0 R >>"),
            put(&mut pdf, 3, "<< /Type /Pages /Kids [] /Count 0 >>"),
            put(&mut pdf, 4, 40),
            put(&mut pdf, 5, 50),
        ];
        let table = pdf.len();
        let own = entries.iter().map(|(_, at)| format!("{at:010} 00000 n \n"));
        let rows: Vec<_> = own.chain(rows.iter().map(ToString::to_string)).collect();
        let count = rows.len() + 1;
        let rows = rows.concat();
        pdf.extend(
            format!(
                "xref\n1 {count}\n0000000000 65535 f \n{rows}trailer\n<< /Size 9 /Root 2 0 R >>\n"
            )
            .bytes(),
        );
        (pdf, entries, table)
    }

    #[test]
    fn a_shifted_table_loses_no_object() {
        let past = "0099999999 00000 n \n";
        for (name, rows) in [("shifted", &[][..]), ("with rows past the end", &[past; 2])] {
            let (pdf, entries, table) = shifted(rows);
            let xref = opened(pdf, table);
            for _ in 0..2 {
                for (number, at) in &entries {
                    let found = xref.find(id(*number as u32));
                    assert_eq!(found, copy_at(*at), "{name}, {number}");
                }
                assert_eq!(
                    numbers(&xref, [1, 4, 5]),
                    [Some(10), Some(40), Some(50)],
                    "{name}"
                );
                assert_eq!(xref.find(id(8)), Found::Nothing, "{name}");
                assert!(!xref.is_rebuilt() && !xref.is_sound(), "{name}");
            }
        }
    }

    #[test]
    fn a_free_row_counts_only_in_a_section_that_does_not_mislead() {
        for misleads in [false, true] {
            let (mut pdf, mut entries) = start();
            entries.extend([5, 6].map(|number| put(&mut pdf, number, number)));
            let oldest = put_table(&mut pdf, &entries, "");
            // The place of the stream is written once it is known.
            let own = [6, 7, 8].map(|number| put(&mut pdf, number, number * 10));
            let mut rows = own;
            for row in rows.iter_mut().skip(if misleads { 1 } else { 2 }) {
                row.1 += 3;
            }
            let more = format!("/XRefStm 0000000000 /Prev {oldest}");
            let newest = put_table(&mut pdf, &rows, &more);
            let at = findr_needle(&pdf, b"trailer").unwrap();
            pdf.splice(at..at, *b"5 1\n0000000000 00001 f \n");
            let (_, five) = put(&mut pdf, 5, 51);
            let nine = pdf.len();
            pdf.extend(section("/W [1 2 1] /Index [3 1]", &[0, 0, 0, 0]));
            let at = findr_needle(&pdf, b"/XRefStm ").unwrap() + 9;
            pdf[at..at + 10].copy_from_slice(format!("{nine:010}").as_bytes());

            let xref = opened(pdf, newest);
            let expected = if misleads {
                copy_at(five)
            } else {
                Found::Nothing
            };
            for _ in 0..2 {
                assert_eq!(xref.find(id(5)), expected, "misleads: {misleads}");
                assert_eq!(xref.find(id(3)), Found::Nothing, "misleads: {misleads}");
                assert_eq!(numbers(&xref, [6, 7, 8]), [Some(60), Some(70), Some(80)]);
            }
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
            let xref = opened(pdf, newest);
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
            assert_eq!(xref.may_have_lost(id(5)), place.is_none(), "{name}");
        }
    }

    #[test]
    fn an_object_in_an_older_copy_of_a_stream_is_told() {
        for (name, newer, newer_unread) in [
            ("one copy", None, false),
            ("a newer one that cannot be read", Some(UNREAD), true),
        ] {
            let (mut pdf, mut entries) = start();
            put(&mut pdf, 6, members(&[(7, "70")]));
            if let Some(newer) = newer {
                put(&mut pdf, 6, newer);
            }
            entries.push((6, entries[2].1 + 3));
            let oldest = put_table(&mut pdf, &entries, "");
            let newest = pdf.len();
            let dict = format!("/W [1 1 1] /Index [7 1] /Prev {oldest}");
            pdf.extend(section(&dict, &[2, 6, 0]));
            let xref = opened(pdf, newest);
            let place = ObjectPlace::Packed {
                stream: 6,
                index: 0,
            };
            let expected = if newer_unread {
                Found::Scanned {
                    place,
                    newer_unread,
                }
            } else {
                Found::Row(place)
            };
            assert_eq!(xref.find(id(7)), expected, "{name}");
            assert_eq!(numbers(&xref, [7]), [Some(70)], "{name}");
        }
    }

    #[test]
    fn a_row_that_leads_to_nothing_is_no_damage() {
        let (mut pdf, mut entries) = start();
        let string = put(&mut pdf, 5, "(a string)");
        let table = |entries: &[(usize, usize)], mut pdf: Vec<u8>| {
            let newest = put_table(&mut pdf, entries, "");
            opened(pdf, newest)
        };
        entries.push(string);
        for (name, at) in [
            ("at 0", 0),
            ("past the end", 1 << 20),
            ("in an object", string.1 + 12),
        ] {
            let mut entries = entries.clone();
            entries.push((6, at));
            let xref = table(&entries, pdf.clone());
            assert_eq!(xref.look_up(id(6)), (Found::Nothing, None), "{name}");
            assert!(xref.is_sound() && !xref.may_have_lost(id(6)), "{name}");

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
    fn a_row_that_leads_to_another_object_is_one_whatever_type_is_asked_for() {
        let (mut pdf, mut entries) = start();
        let own = entries[2].1;
        entries[2].1 = entries[0].1;
        let newest = put_table(&mut pdf, &entries, "");
        for read_first in [false, true] {
            let xref = opened(pdf.clone(), newest);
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
        assert!(opened(pdf.clone(), newest).is_sound());

        let xref = fallback(end(pdf, 0), b"").unwrap();
        assert!(xref.is_rebuilt() && !xref.is_sound());
        assert_eq!(xref.find(id(4)), copy_at(entries[2].1));
        let place = ObjectPlace::Offset(entries[3].1);
        assert_eq!(xref.look_up(id(5)), (Found::Lost(Some(place)), None));
        assert_eq!(xref.look_up(id(6)), (Found::Nothing, None));
    }
}
