# Sorting proof with local arithmetic syntax

The second proof uses the exact same SortOrigin target as V1. It keeps
the selected insertion sort executable unchanged. The inherited
InsertionState syntax, binding, core and projection proofs and the
insertion reports use only their arithmetic tuple/renaming facts.
The local ports omit the unrelated observations and decoder imports
that supplied syntactic rewrites. The direct sort cons recovery
uses original graph totality and functionality at the same tail.

The inherited source module for each port is recorded in its Lean
docstring. No V1 artifacts or inherited modules were modified.

[Original frozen target and source map](SORT-ORIGIN-SOURCE-MAP.md)
