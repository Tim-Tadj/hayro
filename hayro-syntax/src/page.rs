//! Reading the pages of a PDF document.

use crate::content::{TypedIter, UntypedIter};
use crate::object::Array;
use crate::object::Dict;
use crate::object::Name;
use crate::object::Rect;
use crate::object::Stream;
use crate::object::array::ArrayIter;
use crate::object::dict::keys::*;
use crate::object::{MaybeRef, ObjRef, Object, ObjectIdentifier, ObjectLike};
use crate::reader::ReaderContext;
use crate::sync::{Arc, FxHashSet, OnceLock};
use crate::transform::Transform;
use crate::util::FloatExt;
use crate::xref::XRef;
use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use core::ops::Deref;

/// A value and the page tree node that has it.
type Held<'a, T> = Option<(T, Dict<'a>)>;

fn held<'a, T: ObjectLike<'a> + Clone>(
    node: &Dict<'a>,
    key: &[u8],
    above: &Held<'a, T>,
) -> Held<'a, T> {
    let own = node.get::<T>(key).map(|value| (value, node.clone()));
    own.or_else(|| above.clone())
}

/// What the kids of a page tree node inherit.
#[derive(Debug, Clone)]
struct PagesContext<'a> {
    media_box: Held<'a, Rect>,
    crop_box: Held<'a, Rect>,
    rotate: Held<'a, i32>,
    resources: Held<'a, Dict<'a>>,
    id: Option<ObjectIdentifier>,
    /// Whether the `Parent` of each node up from here is the node that lists it.
    is_linked: bool,
}

impl<'a> PagesContext<'a> {
    fn new() -> Self {
        Self {
            media_box: None,
            crop_box: None,
            rotate: None,
            resources: None,
            id: None,
            is_linked: true,
        }
    }

    fn below(&self, node: &PageTreeNode<'a>) -> Self {
        Self {
            media_box: held(&node.inner, MEDIA_BOX, &self.media_box),
            crop_box: held(&node.inner, CROP_BOX, &self.crop_box),
            rotate: held(&node.inner, ROTATE, &self.rotate),
            resources: held(&node.inner, RESOURCES, &self.resources),
            id: node.id,
            is_linked: self.is_linked && self.is_parent_of(&node.inner),
        }
    }

    fn is_parent_of(&self, kid: &Dict<'a>) -> bool {
        match kid.get_ref(PARENT) {
            Some(parent) => self.id == Some(parent.into()),
            None => !kid.contains_key(PARENT),
        }
    }

    fn holder_of(&self, key: &[u8]) -> Option<&Dict<'a>> {
        fn holder<'b, 'a, T>(held: &'b Held<'a, T>) -> Option<&'b Dict<'a>> {
            held.as_ref().map(|(_, node)| node)
        }

        match key {
            MEDIA_BOX => holder(&self.media_box),
            CROP_BOX => holder(&self.crop_box),
            ROTATE => holder(&self.rotate),
            RESOURCES => holder(&self.resources),
            _ => None,
        }
    }
}

/// What a page can inherit.
const INHERITABLE: [&[u8]; 4] = [MEDIA_BOX, CROP_BOX, ROTATE, RESOURCES];

/// Whether `dict` has a `key` that can be read.
fn has_readable(dict: &Dict<'_>, key: &[u8]) -> bool {
    match key {
        MEDIA_BOX | CROP_BOX => dict.get::<Rect>(key).is_some(),
        ROTATE => dict.get::<i32>(key).is_some(),
        RESOURCES => dict.get::<Dict<'_>>(key).is_some(),
        _ => dict.contains_key(key),
    }
}

/// A node of the page tree.
pub struct PageTreeNode<'a> {
    id: Option<ObjectIdentifier>,
    inner: Dict<'a>,
}

impl<'a> PageTreeNode<'a> {
    /// The object the node is, or `None` for one written inside the list of another.
    pub fn id(&self) -> Option<ObjectIdentifier> {
        self.id
    }

    /// Get the raw dictionary of the node.
    pub fn raw(&self) -> &Dict<'a> {
        &self.inner
    }
}

/// A structure holding the pages of a PDF document.
pub struct Pages<'a> {
    pages: Vec<Page<'a>>,
    nodes: Vec<PageTreeNode<'a>>,
    xref: &'a XRef,
}

impl<'a> Pages<'a> {
    pub(crate) fn new(
        pages_dict: &Dict<'a>,
        ctx: &ReaderContext<'a>,
        xref: &'a XRef,
    ) -> Option<Self> {
        let mut pages = vec![];
        let mut nodes = vec![];
        resolve_pages(pages_dict, &mut pages, &mut nodes, ctx)?;

        Some(Self { pages, nodes, xref })
    }

    pub(crate) fn new_brute_force(ctx: &ReaderContext<'a>, xref: &'a XRef) -> Option<Self> {
        let mut pages = vec![];
        let above = Arc::new(PagesContext::new());

        for object in xref.objects() {
            if let Some(dict) = object.into_dict()
                && let Some(page) = Page::new(&dict, dict.obj_id(), &above, ctx, true)
            {
                pages.push(page);
            }
        }

        if pages.is_empty() {
            return None;
        }

        let nodes = vec![];

        Some(Self { pages, nodes, xref })
    }

    /// The nodes of the page tree, the root first. None where the pages were found without it.
    pub fn nodes(&self) -> &[PageTreeNode<'a>] {
        &self.nodes
    }

    /// Return the xref table (of the document the pages belong to).
    pub fn xref(&self) -> &'a XRef {
        self.xref
    }
}

impl<'a> Deref for Pages<'a> {
    type Target = [Page<'a>];

    fn deref(&self) -> &Self::Target {
        &self.pages
    }
}

struct PageTreeFrame<'a> {
    kids: ArrayIter<'a>,
    ctx: Arc<PagesContext<'a>>,
}

impl<'a> PageTreeFrame<'a> {
    fn new(node: &PageTreeNode<'a>, above: &PagesContext<'a>) -> Option<Self> {
        Some(Self {
            kids: node.inner.get::<Array<'a>>(KIDS)?.raw_iter(),
            ctx: Arc::new(above.below(node)),
        })
    }
}

fn resolve_pages<'a>(
    pages_dict: &Dict<'a>,
    entries: &mut Vec<Page<'a>>,
    nodes: &mut Vec<PageTreeNode<'a>>,
    reader_ctx: &ReaderContext<'a>,
) -> Option<()> {
    let mut visited = FxHashSet::default();
    let root = PageTreeNode {
        id: pages_dict.obj_id(),
        inner: pages_dict.clone(),
    };

    visited.extend(root.id);

    let mut stack = vec![PageTreeFrame::new(&root, &PagesContext::new())?];
    nodes.push(root);

    while let Some(frame) = stack.last_mut() {
        let Some(kid) = frame.kids.next() else {
            stack.pop();

            continue;
        };

        let Some((id, dict)) = dict_of(kid, &mut visited, reader_ctx) else {
            continue;
        };

        if is_node(&dict, reader_ctx) {
            let node = PageTreeNode { id, inner: dict };
            let child = PageTreeFrame::new(&node, &frame.ctx);
            nodes.push(node);
            stack.extend(child);
        } else if let Some(page) = Page::new(&dict, id, &frame.ctx, reader_ctx, false) {
            entries.push(page);
        }
    }

    Some(())
}

/// The dictionary `kid` is or leads to, also through objects that are only a reference, and the
/// object it is. `None` where the way there was `visited`.
fn dict_of<'a>(
    kid: MaybeRef<Object<'a>>,
    visited: &mut FxHashSet<ObjectIdentifier>,
    ctx: &ReaderContext<'a>,
) -> Option<(Option<ObjectIdentifier>, Dict<'a>)> {
    let mut id = match kid {
        MaybeRef::Ref(id) => ObjectIdentifier::from(id),
        MaybeRef::NotRef(object) => return Some((None, object.into_dict()?)),
    };

    while visited.insert(id) {
        if let Some(dict) = ctx.xref().get_with::<Dict<'a>>(id, ctx) {
            return Some((Some(id), dict));
        }

        id = ctx.xref().get_with::<ObjRef>(id, ctx)?.into();
    }

    None
}

/// Whether `dict` is a page tree node and not a page, whatever its `Type` says.
fn is_node<'a>(dict: &Dict<'a>, ctx: &ReaderContext<'a>) -> bool {
    let kids = dict.get::<Array<'_>>(KIDS);

    match type_of(dict).as_deref() {
        Some(PAGES) => true,
        // The kids of a page that is a form field as well are fields.
        Some(PAGE) => kids.is_some_and(|kids| {
            kids.raw_iter().any(|kid| {
                let kid = dict_of(kid, &mut FxHashSet::default(), ctx);
                kid.is_some_and(|(_, kid)| matches!(type_of(&kid).as_deref(), Some(PAGE | PAGES)))
            })
        }),
        // Lenient: without `Kids`, a missing or unknown `Type` is a page (corpus 0083781).
        _ => kids
            .is_some_and(|kids| !dict.contains_key(CONTENTS) || kids.raw_iter().next().is_some()),
    }
}

fn type_of<'a>(dict: &Dict<'a>) -> Option<Name<'a>> {
    dict.get::<Name<'_>>(TYPE)
}

/// The rotation of the page.
#[derive(Debug, Copy, Clone)]
pub enum Rotation {
    /// No rotation.
    None,
    /// A rotation of 90 degrees.
    Horizontal,
    /// A rotation of 180 degrees.
    Flipped,
    /// A rotation of 270 degrees.
    FlippedHorizontal,
}

/// A PDF page.
pub struct Page<'a> {
    id: Option<ObjectIdentifier>,
    inner: Dict<'a>,
    above: Arc<PagesContext<'a>>,
    media_box: Rect,
    crop_box: Rect,
    rotation: Rotation,
    page_streams: OnceLock<Option<Box<[u8]>>>,
    resources: Resources<'a>,
    ctx: ReaderContext<'a>,
}

impl<'a> Page<'a> {
    fn new(
        dict: &Dict<'a>,
        id: Option<ObjectIdentifier>,
        above: &Arc<PagesContext<'a>>,
        reader_ctx: &ReaderContext<'a>,
        brute_force: bool,
    ) -> Option<Self> {
        if brute_force && !dict.contains_key(CONTENTS) {
            return None;
        }

        let media_box = dict
            .get::<Rect>(MEDIA_BOX)
            .or(above.media_box.as_ref().map(|(rect, _)| *rect))
            .unwrap_or(A4);

        let crop_box = dict
            .get::<Rect>(CROP_BOX)
            .or(above.crop_box.as_ref().map(|(rect, _)| *rect))
            .unwrap_or(media_box);

        let rotation = match dict
            .get::<i32>(ROTATE)
            .or(above.rotate.as_ref().map(|(rotate, _)| *rotate))
            .unwrap_or(0)
            .rem_euclid(360)
        {
            0 => Rotation::None,
            90 => Rotation::Horizontal,
            180 => Rotation::Flipped,
            270 => Rotation::FlippedHorizontal,
            _ => Rotation::None,
        };

        let resources = Resources::new(
            dict.get::<Dict<'a>>(RESOURCES)
                .or_else(|| above.resources.as_ref().map(|(dict, _)| dict.clone()))
                .unwrap_or_default(),
        );

        Some(Self {
            id,
            inner: dict.clone(),
            above: above.clone(),
            media_box,
            crop_box,
            rotation,
            page_streams: OnceLock::new(),
            resources,
            ctx: reader_ctx.clone(),
        })
    }

    fn operations_impl(&self) -> Option<UntypedIter<'_>> {
        let stream = self.page_stream()?;
        let iter = UntypedIter::new(stream);

        Some(iter)
    }

    /// Return the decoded content stream of the page.
    pub fn page_stream(&self) -> Option<&[u8]> {
        let convert_single = |s: Stream<'_>| {
            let data = s.decoded_data().ok()?;
            Some(data.into_owned())
        };

        self.page_streams
            .get_or_init(|| {
                if let Some(stream) = self.inner.get::<Stream<'_>>(CONTENTS) {
                    convert_single(stream)
                } else if let Some(array) = self.inner.get::<Array<'_>>(CONTENTS) {
                    let streams = array.filter_iter::<Stream<'_>>().flat_map(convert_single);

                    let mut collected = vec![];

                    for stream in streams {
                        collected.extend(stream);
                        // Streams must have at least one whitespace in-between.
                        collected.push(b' ');
                    }

                    Some(collected)
                } else {
                    None
                }
                .map(Vec::into_boxed_slice)
            })
            .as_deref()
    }

    /// Get the resources of the page.
    pub fn resources(&self) -> &Resources<'a> {
        &self.resources
    }

    /// Get the media box of the page.
    pub fn media_box(&self) -> Rect {
        self.media_box
    }

    /// Get the rotation of the page.
    pub fn rotation(&self) -> Rotation {
        self.rotation
    }

    /// Get the crop box of the page.
    pub fn crop_box(&self) -> Rect {
        self.crop_box
    }

    /// Return the intersection of crop box and media box.
    pub fn intersected_crop_box(&self) -> Rect {
        self.crop_box().intersect(self.media_box())
    }

    /// Return the dimensions of the intersected crop box, or A4 for zero-area pages.
    pub fn base_dimensions(&self) -> (f32, f32) {
        let crop_box = self.intersected_crop_box();

        if (crop_box.width() as f32).is_nearly_zero() || (crop_box.height() as f32).is_nearly_zero()
        {
            (A4.width() as f32, A4.height() as f32)
        } else {
            (
                crop_box.width().max(1.0) as f32,
                crop_box.height().max(1.0) as f32,
            )
        }
    }

    /// Return the rotated width and height of the page.
    pub fn render_dimensions(&self) -> (f32, f32) {
        let (mut base_width, mut base_height) = self.base_dimensions();

        if matches!(
            self.rotation(),
            Rotation::Horizontal | Rotation::FlippedHorizontal
        ) {
            core::mem::swap(&mut base_width, &mut base_height);
        }

        (base_width, base_height)
    }

    /// Return an untyped iterator over the operators of the page's content stream.
    pub fn operations(&self) -> UntypedIter<'_> {
        self.operations_impl().unwrap_or(UntypedIter::empty())
    }

    /// Get the raw dictionary of the page.
    pub fn raw(&self) -> &Dict<'a> {
        &self.inner
    }

    /// The object the page is, or `None` for one written inside the list of a page tree node.
    pub fn id(&self) -> Option<ObjectIdentifier> {
        self.id
    }

    /// The dictionary the page has its `key` from: its own, or that of a node above it. `None`
    /// where neither has one that can be read.
    pub fn holder_of(&self, key: impl AsRef<[u8]>) -> Option<&Dict<'a>> {
        let key = key.as_ref();

        match has_readable(&self.inner, key) {
            true => Some(&self.inner),
            false => self.above.holder_of(key),
        }
    }

    /// Whether going up by `Parent`, as other readers do, leads to nothing this page does not
    /// have from the nodes that list it.
    pub fn parents_agree(&self) -> bool {
        if self.above.is_linked && self.above.is_parent_of(&self.inner) {
            return true;
        }

        let mut missing = INHERITABLE.to_vec();
        missing.retain(|key| !has_readable(&self.inner, key));

        let mut visited = FxHashSet::default();
        let mut next = self.inner.get::<Dict<'a>>(PARENT);

        while let Some(node) = next.filter(|node| visited.insert(node.obj_id())) {
            for key in missing.extract_if(.., |key| has_readable(&node, key)) {
                let listed = self.above.holder_of(key);
                let listed = listed.and_then(|dict| dict.get_raw::<Object<'a>>(key));

                if listed != node.get_raw::<Object<'a>>(key) {
                    return false;
                }
            }

            next = node.get::<Dict<'a>>(PARENT);
        }

        true
    }

    /// Get the xref table (of the document the page belongs to).
    pub fn xref(&self) -> &'a XRef {
        self.ctx.xref()
    }

    /// Return a typed iterator over the operators of the page's content stream.
    pub fn typed_operations(&self) -> TypedIter<'_> {
        TypedIter::from_untyped(self.operations())
    }

    /// Return the initial transform for rendering the page.
    pub fn initial_transform(&self, invert_y: bool) -> Transform {
        let crop_box = self.intersected_crop_box();
        let (_, base_height) = self.base_dimensions();
        let (width, height) = self.render_dimensions();

        let horizontal_t = Transform::ROTATE_CW_90 * Transform::translate((0.0, -width as f64));
        let flipped_horizontal_t =
            Transform::translate((0.0, height as f64)) * Transform::ROTATE_CCW_90;

        let rotation_transform = match self.rotation() {
            Rotation::None => Transform::IDENTITY,
            Rotation::Horizontal => {
                if invert_y {
                    horizontal_t
                } else {
                    flipped_horizontal_t
                }
            }
            Rotation::Flipped => {
                Transform::scale(-1.0) * Transform::translate((-width as f64, -height as f64))
            }
            Rotation::FlippedHorizontal => {
                if invert_y {
                    flipped_horizontal_t
                } else {
                    horizontal_t
                }
            }
        };

        let inversion_transform = if invert_y {
            Transform::new([1.0, 0.0, 0.0, -1.0, 0.0, base_height as f64])
        } else {
            Transform::IDENTITY
        };

        rotation_transform
            * inversion_transform
            * Transform::translate((-crop_box.x0, -crop_box.y0))
    }
}

/// A structure keeping track of the resources of a page.
#[derive(Clone, Debug)]
pub struct Resources<'a> {
    /// The raw dictionary of external graphics states.
    pub ext_g_states: Dict<'a>,
    /// The raw dictionary of fonts.
    pub fonts: Dict<'a>,
    /// The raw dictionary of properties.
    pub properties: Dict<'a>,
    /// The raw dictionary of color spaces.
    pub color_spaces: Dict<'a>,
    /// The raw dictionary of x objects.
    pub x_objects: Dict<'a>,
    /// The raw dictionary of patterns.
    pub patterns: Dict<'a>,
    /// The raw dictionary of shadings.
    pub shadings: Dict<'a>,
}

impl<'a> Resources<'a> {
    /// Create a new `Resources` object.
    pub fn new(resources: Dict<'a>) -> Self {
        let ext_g_states = resources.get::<Dict<'_>>(EXT_G_STATE).unwrap_or_default();
        let fonts = resources.get::<Dict<'_>>(FONT).unwrap_or_default();
        let color_spaces = resources.get::<Dict<'_>>(COLORSPACE).unwrap_or_default();
        let x_objects = resources.get::<Dict<'_>>(XOBJECT).unwrap_or_default();
        let patterns = resources.get::<Dict<'_>>(PATTERN).unwrap_or_default();
        let shadings = resources.get::<Dict<'_>>(SHADING).unwrap_or_default();
        let properties = resources.get::<Dict<'_>>(PROPERTIES).unwrap_or_default();

        Self {
            ext_g_states,
            fonts,
            color_spaces,
            properties,
            x_objects,
            patterns,
            shadings,
        }
    }

    /// Get an external graphics state by name.
    pub fn get_ext_g_state(&self, name: &Name<'_>) -> Option<Dict<'a>> {
        self.ext_g_states.get(name)
    }

    /// Get a color space by name.
    pub fn get_color_space(&self, name: &Name<'_>) -> Option<Object<'a>> {
        self.color_spaces.get(name)
    }

    /// Get a font by name.
    pub fn get_font(&self, name: &Name<'_>) -> Option<Dict<'a>> {
        self.fonts.get(name)
    }

    /// Get a pattern by name.
    pub fn get_pattern(&self, name: &Name<'_>) -> Option<Object<'a>> {
        self.patterns.get(name)
    }

    /// Get an x object by name.
    pub fn get_x_object(&self, name: &Name<'_>) -> Option<Stream<'a>> {
        self.x_objects.get(name)
    }

    /// Get a shading by name.
    pub fn get_shading(&self, name: &Name<'_>) -> Option<Object<'a>> {
        self.shadings.get(name)
    }
}

const POINTS_PER_INCH: f64 = 72.0;
const POINTS_PER_MM: f64 = 1.0 / (10.0 * 2.54) * POINTS_PER_INCH;

/// The dimension of an A4 page.
pub const A4: Rect = Rect {
    x0: 0.0,
    y0: 0.0,
    x1: 210.0 * POINTS_PER_MM,
    y1: 297.0 * POINTS_PER_MM,
};

pub(crate) mod cached {
    use crate::page::Pages;
    use crate::reader::ReaderContext;
    use crate::xref::XRef;
    use core::ops::Deref;

    // Keep in sync with the `sync` module.
    #[cfg(feature = "std")]
    pub(crate) use std::sync::Arc;

    #[cfg(not(feature = "std"))]
    pub(crate) use alloc::rc::Rc as Arc;

    pub(crate) struct CachedPages {
        pages: Pages<'static>,
        // Must come after `pages`, which borrows from it.
        _xref: Arc<XRef>,
    }

    impl CachedPages {
        pub(crate) fn new(xref: Arc<XRef>) -> Option<Self> {
            // SAFETY:
            // - The XRef's location is stable in memory:
            //   - We wrapped it in a `Arc` (or `Rc` in `no_std`), which implements `StableDeref`.
            //   - The struct owns the `Arc`, ensuring that the inner value is not dropped during the whole
            //     duration.
            // - The internal 'static lifetime is not leaked because its rewritten
            //   to the self-lifetime in `pages()`.
            let xref_reference: &'static XRef = unsafe { core::mem::transmute(xref.deref()) };

            let ctx = ReaderContext::new(xref_reference, false);
            let pages = xref_reference
                .get_with(xref.trailer_data().pages_ref, &ctx)
                .and_then(|p| Pages::new(&p, &ctx, xref_reference))
                .or_else(|| Pages::new_brute_force(&ctx, xref_reference))?;

            Some(Self { pages, _xref: xref })
        }

        pub(crate) fn get(&self) -> &Pages<'_> {
            &self.pages
        }
    }
}
