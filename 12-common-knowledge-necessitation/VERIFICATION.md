# Verification and scope

Revised 29 November 2026. The PDF remains **7 pages**. The added literal-code
transport proof matches the existing chosen-CK transport and original-source
counterexample interfaces. All six numbered statements are unchanged. Both
the source build and an isolated offline build pass, with matching extracted
text and resolved references/citations; the changed page was inspected.
[VERIFICATION.json](VERIFICATION.json) preserves the earlier edition's
record separately from these checks.

The following preparation checks describe the 28 October edition:

Prepared 28 October 2026. The canonical manuscript compiles with cached-resource Tectonic; no network download was needed. A second build in a temporary directory containing only paper.tex, preamble.tex and build_pdf.py also passed, with identical extracted PDF text and page count.

- PDF: 7 pages; approximately 2598 extracted words.
- Numbered theorem-like statements: 3 theorems, 1 lemma, 2 corollarys.
- All embedded fonts are Computer Modern or AMS mathematical fonts.
- No unresolved references/citations, missing-character warnings, overfull boxes or other compiler warnings.
- The manuscript's TeX inputs are local; no private research path or problem identifier occurs in its text.
- Sampled visual inspection: page(s) 1.

[VERIFICATION.json](VERIFICATION.json) records exact source and PDF hashes, font names and isolated-build results. The aggregate report is [here](../FIVE-PAPER-VERIFICATION.json). These are document and integrity checks. The mathematics consists of hand proofs with imported same-model reviews and an author consistency pass; compilation is not mathematical certification, a new independent audit or a priority determination.

Rebuild with `python3 build_pdf.py`. Inspect the PDF with `pdfinfo paper.pdf`, `pdffonts paper.pdf` and `pdftotext paper.pdf -`. On a new TeX installation, the build script's `--online` option permits missing resources to be fetched.
