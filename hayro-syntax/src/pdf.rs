use crate::PdfData;
use crate::object::Object;
use crate::page::Pages;
use crate::page::cached::CachedPages;
use crate::reader::Reader;
use crate::sync::Arc;
use crate::xref::{XRef, XRefError, fallback, root_xref};

pub use crate::crypto::DecryptionError;
use crate::metadata::Metadata;

/// A PDF file.
pub struct Pdf {
    xref: Arc<XRef>,
    header_version: PdfVersion,
    pages: CachedPages,
    data: PdfData,
}

/// An error that occurred while loading a PDF file.
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
pub enum LoadPdfError {
    /// An error occurred while processing an encrypted document.
    Decryption(DecryptionError),
    /// The cross-reference tables of the PDF take too much work to read.
    TooLarge,
    /// The PDF was invalid or could not be parsed due to some other unknown reason.
    Invalid,
}

impl core::fmt::Display for LoadPdfError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Decryption(_) => write!(f, "failed to decrypt PDF"),
            Self::TooLarge => write!(f, "the cross-reference tables are too large"),
            Self::Invalid => write!(f, "invalid PDF"),
        }
    }
}

impl core::error::Error for LoadPdfError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Decryption(e) => Some(e),
            Self::TooLarge | Self::Invalid => None,
        }
    }
}

#[allow(clippy::len_without_is_empty)]
impl Pdf {
    /// Try to read the given PDF file.
    pub fn new(data: impl Into<PdfData>) -> Result<Self, LoadPdfError> {
        Self::new_with_password(data, "")
    }

    /// Try to read the given PDF file with a password.
    pub fn new_with_password(
        data: impl Into<PdfData>,
        password: &str,
    ) -> Result<Self, LoadPdfError> {
        let data = data.into();
        let password = password.as_bytes();
        let version = find_version(data.as_ref()).unwrap_or(PdfVersion::Pdf10);
        let xref = match root_xref(data.clone(), password) {
            Ok(x) => x,
            Err(e) => match e {
                XRefError::Unknown => match fallback(data.clone(), password) {
                    Ok(Some(xref)) => xref,
                    Ok(None) => return Err(LoadPdfError::Invalid),
                    Err(XRefError::Encryption(error)) => {
                        return Err(LoadPdfError::Decryption(error));
                    }
                    Err(_) => return Err(LoadPdfError::Invalid),
                },
                XRefError::TooLarge => return Err(LoadPdfError::TooLarge),
                XRefError::Encryption(e) => return Err(LoadPdfError::Decryption(e)),
            },
        };
        let xref = Arc::new(xref);

        let pages = CachedPages::new(xref.clone()).ok_or(LoadPdfError::Invalid)?;

        Ok(Self {
            xref,
            header_version: version,
            pages,
            data,
        })
    }

    /// Return the number of objects present in the PDF file.
    pub fn len(&self) -> usize {
        self.xref.len()
    }

    /// Return an iterator over all objects defined in the PDF file.
    pub fn objects(&self) -> impl IntoIterator<Item = Object<'_>> {
        self.xref.objects()
    }

    /// Return the version of the PDF file.
    pub fn version(&self) -> PdfVersion {
        self.xref
            .trailer_data()
            .version
            .unwrap_or(self.header_version)
    }

    /// Return the underlying data of the PDF file.
    pub fn data(&self) -> &PdfData {
        &self.data
    }

    /// Return the pages of the PDF file.
    pub fn pages(&self) -> &Pages<'_> {
        self.pages.get()
    }

    /// Return the xref of the PDF file.
    pub fn xref(&self) -> &XRef {
        &self.xref
    }

    /// Return the metadata in the document information dictionary of the document.
    pub fn metadata(&self) -> &Metadata {
        self.xref.metadata()
    }
}

fn find_version(data: &[u8]) -> Option<PdfVersion> {
    let data = &data[..data.len().min(2000)];
    let mut r = Reader::new(data);

    while r.forward_tag(b"%PDF-").is_none() {
        r.read_byte()?;
    }

    PdfVersion::from_bytes(r.tail()?)
}

/// The version of a PDF document.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum PdfVersion {
    /// PDF 1.0.
    Pdf10,
    /// PDF 1.1.
    Pdf11,
    /// PDF 1.2.
    Pdf12,
    /// PDF 1.3.
    Pdf13,
    /// PDF 1.4.
    Pdf14,
    /// PDF 1.5.
    Pdf15,
    /// PDF 1.6.
    Pdf16,
    /// PDF 1.7.
    Pdf17,
    /// PDF 2.0.
    Pdf20,
}

impl PdfVersion {
    pub(crate) fn from_bytes(bytes: &[u8]) -> Option<Self> {
        match bytes.get(..3)? {
            b"1.0" => Some(Self::Pdf10),
            b"1.1" => Some(Self::Pdf11),
            b"1.2" => Some(Self::Pdf12),
            b"1.3" => Some(Self::Pdf13),
            b"1.4" => Some(Self::Pdf14),
            b"1.5" => Some(Self::Pdf15),
            b"1.6" => Some(Self::Pdf16),
            b"1.7" => Some(Self::Pdf17),
            b"2.0" => Some(Self::Pdf20),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::object::{ObjectIdentifier, Stream};
    use crate::pdf::{Pdf, PdfVersion};

    #[test]
    fn a_kid_with_kids_is_a_node_and_any_other_is_a_page() {
        for (kid, pages) in [
            ("<< /Type /Pages /Kids [4 0 R 5 0 R] >>", 3),
            ("<< /Kids [4 0 R 5 0 R] >>", 3),
            ("<< /Type /Page /Kids [4 0 R 5 0 R] >>", 3),
            ("<< /Type /Odd /Kids 6 0 R >>", 3),
            ("<< /Kids [] >>", 1),
            ("<< /Type /Page /Kids [] >>", 2),
            ("<< /Contents 8 0 R /Kids [] >>", 2),
            ("<< /Contents 8 0 R /Kids [4 0 R 5 0 R] >>", 3),
            ("<< /Type /Page /Kids [9 0 R] >>", 2),
            ("<< /Type /Page /Kids [9 0 R 4 0 R] >>", 3),
            ("<< /Type /Page /Kids [99 0 R] >>", 2),
            ("4 0 R", 2),
            ("10 0 R", 2),
            ("3 0 R", 1),
            ("7 0 R", 1),
            ("99 0 R", 1),
            ("<< /Type /Page /Contents 8 0 R /Kids [] >>", 2),
            ("<< /Type /Page /Contents 8 0 R /Kids [4 0 R 5 0 R] >>", 3),
            ("<< /Kids [3 0 R 7 0 R] >>", 1),
            ("<< /Type /Pages >>", 1),
            ("<< /Type /Page >>", 2),
            ("<< >>", 2),
            ("<< /Kids null >>", 2),
            ("<< /Kids 8 0 R >>", 2),
            ("<< /Type /Page /Kids [10 0 R] >>", 2),
            ("<< /Type /Page /Kids [10 0 R 4 0 R] >>", 3),
            ("<< /Type /Page /Kids [11 0 R] >>", 2),
            ("<< /Type /Page /Kids [<< /Type /Page >>] >>", 2),
        ] {
            let page = "<< /Type /Page >>";
            let pdf = file(&[
                "<< /Type /Catalog /Pages 2 0 R >>",
                "<< /Type /Pages /Kids [3 0 R 7 0 R] /Count 3 >>",
                kid,
                page,
                page,
                "[4 0 R 5 0 R]",
                page,
                "null",
                "<< /Subtype /Widget >>",
                "5 0 R",
                "11 0 R",
            ]);
            assert_eq!(pdf.pages().len(), pages, "{kid}");
        }
    }

    fn file(objects: &[&str]) -> Pdf {
        let mut file = b"%PDF-1.7\n".to_vec();
        for (index, object) in objects.iter().enumerate() {
            let object = std::format!("{} 0 obj\n{object}\nendobj\n", index + 1);
            file.extend(object.bytes());
        }
        file.extend(b"trailer\n<< /Root 1 0 R >>\n");
        Pdf::new(file).unwrap()
    }

    #[test]
    fn a_page_tells_what_it_has_from_the_nodes_that_list_it() {
        let node = "/MediaBox [0 0 104 99] /Rotate 90 /Resources << /A 1 >>";
        let other = "<< /MediaBox [0 0 104 99] /Parent 6 0 R >>";
        for (page, holder, agree) in [
            ("<< /Parent 3 0 R >>", Some(3), true),
            ("<< >>", Some(3), true),
            ("<< /Parent 3 0 R /MediaBox 5 >>", Some(3), true),
            ("<< /Parent 3 0 R /MediaBox [0 0 104 99] >>", Some(4), true),
            ("<< /Parent 2 0 R >>", Some(3), false),
            ("<< /Parent 2 0 R /MediaBox [0 0 104 99] >>", Some(4), true),
            ("<< /Parent 5 0 R >>", Some(3), true),
            ("<< /Parent 6 0 R >>", Some(3), true),
            ("<< /Parent 7 0 R >>", Some(3), false),
            ("<< /Parent 99 0 R >>", Some(3), true),
            ("<< /Parent null >>", Some(3), true),
            ("<< /Parent << /MediaBox [0 0 50 99] >> >>", Some(3), false),
        ] {
            let pdf = file(&[
                "<< /Type /Catalog /Pages 2 0 R >>",
                "<< /Type /Pages /Kids [3 0 R << /MediaBox [0 0 9 9] >>] /MediaBox [0 0 50 99] >>",
                &std::format!("<< /Kids [4 0 R] /Parent 2 0 R {node} >>"),
                page,
                other,
                "<< /Parent 5 0 R >>",
                "<< /CropBox [0 0 9 9] >>",
            ]);
            let [first, second] = &pdf.pages()[..] else {
                panic!("{page}");
            };
            let held = first.holder_of("MediaBox").and_then(|dict| dict.obj_id());
            assert_eq!(held.map(|id| id.obj_number), holder, "{page}");
            assert_eq!(first.media_box().x1, 104.0, "{page}");
            assert_eq!(first.parents_agree(), agree, "{page}");
            assert!(first.holder_of("CropBox").is_none(), "{page}");
            assert_eq!(first.id().map(|id| id.obj_number), Some(4), "{page}");
            assert_eq!(second.id(), None, "{page}");
            let nodes = pdf.pages().nodes().iter();
            let nodes: Vec<_> = nodes.map(|node| node.id().unwrap().obj_number).collect();
            assert_eq!(nodes, [2, 3], "{page}");
        }
    }

    /// The bytes of a file whose reads start to panic once `fuse` runs out, as a mapped file
    /// on a drive that went away would.
    #[cfg(feature = "std")]
    struct Flaky {
        bytes: Vec<u8>,
        fuse: core::sync::atomic::AtomicIsize,
    }

    #[cfg(feature = "std")]
    impl AsRef<[u8]> for Flaky {
        fn as_ref(&self) -> &[u8] {
            use core::sync::atomic::Ordering;
            assert!(
                self.fuse.fetch_sub(1, Ordering::Relaxed) != 0,
                "read failed"
            );
            &self.bytes
        }
    }

    /// A panic while the xref map is locked for its repair must not poison it: the document
    /// would panic on every later read, also those of other objects on other threads.
    #[cfg(feature = "std")]
    #[test]
    fn panic_during_repair_does_not_poison_the_xref() {
        use core::sync::atomic::Ordering;
        use std::panic::{AssertUnwindSafe, catch_unwind};

        // The entry of object 4 points at object 3, so reading it repairs the table.
        let mut bytes = b"%PDF-1.7
"
        .to_vec();
        let mut offsets = Vec::new();
        for (index, object) in [
            "<< /Type /Catalog /Pages 2 0 R >>",
            "<< /Type /Pages /Kids [3 0 R] /Count 1 >>",
            "<< /Type /Page /Parent 2 0 R /MediaBox [0 0 10 10] >>",
            "<< /Marker true >>",
        ]
        .iter()
        .enumerate()
        {
            offsets.push(bytes.len());
            bytes.extend_from_slice(
                std::format!(
                    "{} 0 obj
{object}
endobj
",
                    index + 1
                )
                .as_bytes(),
            );
        }
        offsets[3] = offsets[2];
        let xref = bytes.len();
        bytes.extend_from_slice(
            b"xref
0 5
0000000000 65535 f 
",
        );
        for offset in offsets {
            bytes.extend_from_slice(
                std::format!(
                    "{offset:010} 00000 n 
"
                )
                .as_bytes(),
            );
        }
        bytes.extend_from_slice(
            std::format!(
                "trailer
<< /Size 5 /Root 1 0 R >>
startxref
{xref}
%%EOF
"
            )
            .as_bytes(),
        );

        let mut panicked = 0;
        // Whichever read of the bytes fails, the document stays readable afterwards.
        for fuse in 0..64 {
            let data = std::sync::Arc::new(Flaky {
                bytes: bytes.clone(),
                fuse: isize::MAX.into(),
            });
            let pdf = Pdf::new(data.clone()).unwrap();
            assert!(!pdf.xref().is_rebuilt());
            data.fuse.store(fuse, Ordering::Relaxed);
            let damaged = ObjectIdentifier::new(4, 0);
            let read = catch_unwind(AssertUnwindSafe(|| {
                pdf.xref().get::<crate::object::Dict<'_>>(damaged)
            }));
            panicked += usize::from(read.is_err());
            data.fuse.store(isize::MAX, Ordering::Relaxed);
            let again = pdf.xref().get::<crate::object::Dict<'_>>(damaged);
            assert!(
                again.is_some_and(|dict| dict.contains_key("Marker")),
                "fuse {fuse}"
            );
            assert!(!pdf.xref().is_rebuilt());
        }
        assert!(panicked > 1, "no read failed inside the repair");
    }

    #[test]
    fn issue_49() {
        let _ = Pdf::new(Vec::new());
    }

    #[test]
    fn pdf_version_header() {
        let data = std::fs::read("../tests/pdfs/other/version_header.pdf").unwrap();
        let pdf = Pdf::new(data).unwrap();

        assert_eq!(pdf.version(), PdfVersion::Pdf17);
    }

    #[test]
    fn pdf_version_catalog() {
        let data = std::fs::read("../tests/pdfs/other/version_catalog.pdf").unwrap();
        let pdf = Pdf::new(data).unwrap();

        assert_eq!(pdf.version(), PdfVersion::Pdf17);
    }

    #[test]
    fn xref_stream_in_encrypted_pdf() {
        let data = std::fs::read("../tests/pdfs/custom/catalog-in-objstm-aes.pdf").unwrap();
        let pdf = Pdf::new(data).unwrap();
        let stream = pdf
            .xref()
            .get::<Stream<'_>>(ObjectIdentifier::new(13, 0))
            .unwrap();

        assert_eq!(stream.decoded().unwrap().len(), 98);
    }
}
