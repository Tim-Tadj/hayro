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
use crate::object::dict::probe_dict;
use crate::object::indirect::IndirectObject;
use crate::object::{Array, MaybeRef, ObjRef};
use crate::object::{DateTime, Dict};
use crate::object::{Object, ObjectLike};
use crate::pdf::PdfVersion;
use crate::reader::Reader;
use crate::reader::{Readable, ReaderContext, ReaderExt};
use crate::sync::{Arc, FxHashMap, OnceLock, RwLock, RwLockExt};
use crate::trivia::is_white_space_character;
use crate::util::findr_needle;
use crate::{PdfData, object};
use alloc::boxed::Box;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::cmp::max;
use core::iter;
use core::ops::{Deref, Range};

pub(crate) const XREF_ENTRY_LEN: usize = 20;

#[derive(Debug, Copy, Clone)]
pub(crate) enum XRefError {
    Unknown,
    Encryption(DecryptionError),
}

pub(crate) fn root_xref(data: PdfData, password: &[u8]) -> Result<XRef, XRefError> {
    let mut xref_map = FxHashMap::default();
    let xref_pos = find_last_xref_pos(data.as_ref()).ok_or(XRefError::Unknown)?;
    let trailer =
        populate_xref_impl(data.as_ref(), xref_pos, &mut xref_map).ok_or(XRefError::Unknown)?;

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
    fallback_xref_map_inner(data, ReaderContext::dummy(), true, password)
}

fn fallback_xref_map_inner<'a>(
    data: &'a PdfData,
    mut dummy_ctx: ReaderContext<'a>,
    recurse: bool,
    password: &[u8],
) -> (MapRepr, Option<XRefInput<'a>>) {
    let mut xref_map: XrefMap = FxHashMap::default();
    let mut lost = BTreeMap::new();
    let mut headers = vec![];
    let mut has_unread_streams = false;
    let mut stream_ids = BTreeSet::new();
    let mut trailer_dicts = vec![];
    let mut root_ref = None;

    let mut r = Reader::new(data.as_ref());

    let mut last_obj = None;

    loop {
        let cur_pos = r.offset();

        let mut old_r = r.clone();

        if r.peek_byte().is_some_and(|b: u8| b.is_ascii_digit()) {
            if let Some(obj_id) = r.read::<ObjectIdentifier>(&dummy_ctx) {
                let mut cloned = r.clone();
                cloned.skip_white_spaces_and_comments();
                if cloned.skip::<Object<'_>>(false).is_some() {
                    headers.push((cur_pos, obj_id));
                    xref_map.insert(obj_id, EntryType::Normal(cur_pos));
                    last_obj = Some((obj_id, cur_pos));
                    dummy_ctx.set_obj_number(obj_id);
                } else {
                    lost.insert(obj_id, EntryType::Normal(cur_pos));
                }
            } else {
                r.forward_while(|b| !is_white_space_character(b));
            }
        } else {
            let mut probe_reader = r.clone();
            if r.peek_bytes(2).is_some_and(|b| b == b"<<")
                && let Some(probe) =
                    { probe_dict(&mut probe_reader, &dummy_ctx, Some(b"<<"), b">>") }
            {
                r = probe_reader;
                let replaces_stream = last_obj.is_some_and(|(id, _)| stream_ids.contains(&id));
                if probe.has_root || probe.has_type || replaces_stream {
                    let mut dict_reader = Reader::new(probe.data);
                    if let Some(dict) = dict_reader.read_with_context::<Dict<'_>>(&dummy_ctx) {
                        if probe.has_root && dict.contains_key(ROOT) {
                            trailer_dicts.push(dict.clone());
                        }

                        if dict
                            .get::<Name<'_>>(TYPE)
                            .is_some_and(|n| n.as_str() == "Catalog")
                        {
                            root_ref = last_obj.map(|(id, _)| id);
                        }

                        let is_object_stream = dict.get::<Name<'_>>(TYPE).as_deref()
                            == Some(b"ObjStm")
                            || (replaces_stream
                                && dict.contains_key(N)
                                && dict.contains_key(FIRST));

                        if is_object_stream
                            && {
                                let mut after_dict = r.clone();
                                after_dict.skip_white_spaces_and_comments();
                                after_dict.forward_tag(b"stream").is_some()
                            }
                            && let Some((stream_id, stream_pos)) = last_obj
                        {
                            stream_ids.insert(stream_id);

                            let obj_stream = old_r
                                .read_indirect::<Stream<'_>>(&dummy_ctx)
                                .and_then(|stream| ObjectStream::new(&stream));
                            let members = obj_stream.as_ref().and_then(|s| s.members.as_ref());
                            has_unread_streams |= members.is_none();

                            for (idx, (obj_num, _)) in members.into_iter().flatten().enumerate() {
                                let id = ObjectIdentifier::new(*obj_num, 0);
                                if matches!(xref_map.get(&id), Some(EntryType::Normal(_))) {
                                    continue;
                                }

                                let entry = EntryType::StreamCopy(stream_pos, idx as u32);
                                // An earlier copy may still have what this one lost.
                                if obj_stream
                                    .as_ref()
                                    .and_then(|s| s.get::<Object<'_>>(idx as u32, &dummy_ctx))
                                    .is_some()
                                {
                                    xref_map.insert(id, entry);
                                } else {
                                    lost.insert(id, entry);
                                }
                            }
                        }
                    }
                }
            } else {
                let old_pos = r.offset;
                r.forward_while(|b| !is_white_space_character(b));
                if r.offset == old_pos {
                    r.read_byte();
                }
            }
        }

        if r.at_end() {
            break;
        }
    }

    let mut trailer_dict = None;

    for dict in trailer_dicts {
        if let Some(root_id) = dict.get_raw::<Dict<'_>>(ROOT) {
            let check = |dict: &Dict<'_>| -> bool { dict.contains_key(PAGES) };

            match root_id {
                MaybeRef::Ref(r) => match xref_map.get(&r.into()) {
                    Some(EntryType::Normal(offset)) => {
                        let mut reader = Reader::new(&data.as_ref()[*offset..]);

                        if let Some(obj) =
                            reader.read_with_context::<IndirectObject<Dict<'_>>>(&dummy_ctx)
                            && {
                                let obj = obj.get();
                                check(&obj)
                            }
                        {
                            trailer_dict = Some(dict);
                        }
                    }
                    Some(EntryType::StreamCopy(offset, idx)) => {
                        let mut reader = Reader::new(&data.as_ref()[*offset..]);

                        if let Some(stream) =
                            reader.read_with_context::<IndirectObject<Stream<'_>>>(&dummy_ctx)
                            && let Some(object_stream) = ObjectStream::new(&stream.get())
                            && let Some(obj) = object_stream.get::<Dict<'_>>(*idx, &dummy_ctx)
                            && check(&obj)
                        {
                            trailer_dict = Some(dict);
                        }
                    }
                    _ => {}
                },
                MaybeRef::NotRef(d) => {
                    if check(&d) {
                        trailer_dict = Some(dict);
                    }
                }
            }
        }
    }

    let has_encryption = trailer_dict
        .as_ref()
        .is_some_and(|t| t.contains_key(ENCRYPT));

    let input = trailer_dict
        .map(|d| XRefInput::TrailerDictData(d.data()))
        .or(root_ref.map(XRefInput::RootRef));

    let map = MapRepr {
        xref_map,
        repaired: true,
        lost,
        has_unread_streams,
        headers,
        ..MapRepr::default()
    };

    if (has_encryption || has_unread_streams)
        && recurse
        && let Some(input) = input
        // Redo with a context that decrypts and resolves references, to read the object streams
        // that need it.
        && let Ok(xref) = XRef::new(data.clone(), map.clone(), input, password)
    {
        let ctx = ReaderContext::new(&xref, false);
        let (patched_map, _) = fallback_xref_map_inner(data, ctx, false, password);

        return (patched_map, Some(input));
    }

    (map, input)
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
    finder.read_without_context::<i32>()?.try_into().ok()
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

fn populate_xref_impl<'a>(data: &'a [u8], pos: usize, xref_map: &mut XrefMap) -> Option<&'a [u8]> {
    let mut visited = BTreeSet::new();
    populate_xref_impl_inner(data, pos, xref_map, &mut visited)
}

const MAX_XREF_CHAIN_DEPTH: usize = 256;

fn populate_xref_impl_inner<'a>(
    data: &'a [u8],
    pos: usize,
    xref_map: &mut XrefMap,
    visited: &mut BTreeSet<usize>,
) -> Option<&'a [u8]> {
    if !visited.insert(pos) {
        return None;
    }

    if visited.len() > MAX_XREF_CHAIN_DEPTH {
        return None;
    }

    let mut reader = Reader::new(data);
    reader.jump(pos);
    // In case the position points to before the object number of a xref stream.
    reader.skip_white_spaces_and_comments();

    let mut r2 = reader.clone();
    if reader
        .clone()
        .read_without_context::<ObjectIdentifier>()
        .is_some()
    {
        populate_from_xref_stream(data, &mut r2, xref_map, visited)
    } else {
        populate_from_xref_table(data, &mut r2, xref_map, visited)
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

fn populate_from_xref_table<'a>(
    data: &'a [u8],
    reader: &mut Reader<'a>,
    insert_map: &mut XrefMap,
    visited: &mut BTreeSet<usize>,
) -> Option<&'a [u8]> {
    let trailer = {
        let mut reader = reader.clone();
        read_xref_table_trailer(&mut reader, &ReaderContext::dummy())?
    };

    reader.skip_white_spaces();
    reader.forward_tag(b"xref")?;
    reader.skip_white_spaces();

    let mut max_obj = 0;

    if let Some(prev) = trailer.get::<i32>(PREV) {
        populate_xref_impl_inner(data, prev as usize, insert_map, visited)?;
    }

    // In hybrid files, `XRefStm` entries override `Prev` ones.
    if let Some(xref_stm) = trailer.get::<i32>(XREF_STM) {
        populate_xref_impl_inner(data, xref_stm as usize, insert_map, visited)?;
    }

    while let Some(header) = reader.read_without_context::<SubsectionHeader>() {
        reader.skip_white_spaces();

        let start = header.start;
        let end = start.checked_add(header.num_entries)?;

        for obj_number in start..end {
            max_obj = max(max_obj, obj_number);
            let bytes = reader.read_bytes(XREF_ENTRY_LEN)?;
            let entry = XRefEntry::read(bytes)?;

            // Entries beyond `Size` are not ignored.
            if entry.used {
                insert_map.insert(
                    ObjectIdentifier::new(obj_number, entry.gen_number),
                    EntryType::Normal(entry.offset),
                );
            }
        }
    }

    Some(trailer.data())
}

fn populate_from_xref_stream<'a>(
    data: &'a [u8],
    reader: &mut Reader<'a>,
    insert_map: &mut XrefMap,
    visited: &mut BTreeSet<usize>,
) -> Option<&'a [u8]> {
    let stream = reader
        .read_with_context::<IndirectObject<Stream<'_>>>(&ReaderContext::dummy())?
        .get();

    if let Some(prev) = stream.dict().get::<i32>(PREV) {
        let _ = populate_xref_impl_inner(data, prev as usize, insert_map, visited)?;
    }

    let size = stream.dict().get::<u32>(SIZE)?;

    let [f1_len, f2_len, f3_len] = stream.dict().get::<[u8; 3]>(W)?;

    if f2_len == 0 || f2_len > size_of::<u64>() as u8 {
        return None;
    }

    let xref_data = stream.decoded_data().ok()?;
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
                insert_map,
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
            insert_map,
        )?;
    }

    Some(stream.dict().data())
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
    insert_map: &mut XrefMap,
) -> Option<()> {
    for i in 0..num_elements {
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

                insert_map.insert(
                    ObjectIdentifier::new(obj_number, gen_number as i32),
                    EntryType::Normal(offset as usize),
                );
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

                insert_map.insert(
                    ObjectIdentifier::new(obj_number, gen_number),
                    EntryType::ObjStream(obj_stream_number, index),
                );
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

    let id = trailer_dict
        .get::<Array<'_>>(ID)
        .and_then(|a| a.flex_iter().next::<object::String<'_>>())
        .map(|id| id.to_vec())
        .unwrap_or_default();

    Decryptor::new(&encryption_dict, &id, password)
        .map(Some)
        .map_err(XRefError::Encryption)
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
            let at = crate::util::find_needle(&data, header.as_bytes()).unwrap();
            let sound = root_xref(data.clone().into(), b"").unwrap();
            data[at..at + wrong.len()].copy_from_slice(wrong.as_bytes());
            let xref = root_xref(data.into(), b"").unwrap();
            xref.repair();
            assert!(sound.get::<Dict<'_>>(id).is_some());
            assert_eq!(xref.get::<Dict<'_>>(id), sound.get::<Dict<'_>>(id));
            assert!(!xref.is_replaced(id));
        }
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
        let data = [1, 0, 1, 0];
        let mut xref_map = FxHashMap::default();
        let result =
            xref_stream_subsection(&mut Reader::new(&data), u32::MAX, 2, 1, 1, 0, &mut xref_map);
        assert!(result.is_none());
        assert!(xref_map.contains_key(&ObjectIdentifier::new(u32::MAX, 0)));
    }
}
