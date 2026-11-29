# Ordinary marking and finite lowering

The first two non-bottom cases following (L) are ordinary marking down
from ω and finite lowering. Their semantics on original raw tapes are
`NumberedWindowMarkRootAlgorithm.mark` and `.lower`, selected by tags
0 and 1 of `NumberedWindowRootDispatchAlgorithm.parts`.

The new front reads the original term/argument/witness selectors. Marking
keeps the exact head and base, produces a numbered node, uses the finite
label in the root witness, and has no extras. Lowering keeps the numbered
shape, head, stored result, base and extras, and strictly lowers the
stored label. Only these implicit fields are required by the front; the
underlying selected leaf still checks the full original rule, including
any guarded syntax and declaration constraints.

`LabelFrontLeafFit` checks preservation of the numeric leaf calibration
at the same original tapes. `OpenMarkLowerFront` reads all the new
arithmetic checks through the existing head front at either literal
constructor source. To apply the resulting relations to the induction
comparison, the canonical address coordinates of the two raw terms
must be matched to their raw coordinates.
