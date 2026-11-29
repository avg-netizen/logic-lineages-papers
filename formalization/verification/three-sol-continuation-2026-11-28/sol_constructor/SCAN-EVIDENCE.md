# Checked bounded multiset witness scan

Native local receipt `1795856888253809597-16` compiled both constructor
scan proof modules before a later independent module failed. It checked
`exact_ScanAtCurrent`, `exact_ScanPreservesGood`, and
`exact_ScanCompleteBelowBound` with `propext`, `Classical.choice`,
and `Quot.sound`. The checked SHA-256s are

- Target `d7d373cb5b4f8c23a2229efd457c3a6eb96b60a55445cf96cb9e3fc792ebefac`
- Step `5efed1674814406ba736d17a2419b917ecb341d2689f536661c8a9ea5d894295`
- Completeness `d3001ba85949ded4aa0a5aed51a63968528dae189dcd276244df099730e55eb8`

Native local receipt `1795857263112729248-16` checked
`exact_MultisetEarlierFromBound` against the selected comparator before
stopping in the singleton specialization. Its checked proof SHA-256 is
`0a5e6540fa21a1fe97ae51b1eb4e335d5b1d3229f0d40ced4fdfa6b262444edf`.
It has the same three axioms and supplies an accepted multiset clause
from the actual checked witness and a bound produced on the same two
endpoints.

[Frozen source map](SCAN-SOURCE-MAP.md)
