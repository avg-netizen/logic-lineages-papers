# The FAbs raw beta output

Frozen target `LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneConstructorRuleRowsFAbsBetaOutputTargetsV1.lean`  
SHA-256 `a5a5e499f451f1e249bc3aff8032f9abefb7ffa09efe337787b6d17f25c8bbf3`

The FAbs comparison in the manuscript's `ordinals.tex` applies the
reduct's abstraction to an arbitrary admissible argument. The original
raw syntax is the five-field `numberedTerm`. Its FAbs lambda body has
the original head, codomain, predecessor label, shifted base and
shifted extras followed by the new bound zero term.

`FAbsBetaOutput` derives the concrete beta output at the installed
`matrixBetaAt` AST. It applies the original zero-depth cancellation to
both old columns, uses original scratch append on the old extras and
the replacement singleton, then invokes the genuine parser preimage.
At that preimage, the checked matrix constructor row and actual
zero-depth dispatcher emit the original base and appended extras at
the predecessor label.

The inputs are the original syntax and physical parser, predecessor,
shift, cons, and append evidence. Computability of the inserted
argument and passage through the selected least addresses are later
parts of the original constructor instance row.
