# Structural stack codec and boundary laws

Source: the structural induction under computable substitution in
`16-persistent-marking-termination-ordering/sections/ordinals.tex`, lines 183–187.
The nearest-binder-first substitution is defined in `NumberedWindowSyntax.lean`
as `substitute values 0` and instantiated in the arithmetic induction by
`Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2`.
`StackBoundaryRows` copies the four frozen fields `instFree`, `instBottom`,
`instEmpty` and `emptyBound` verbatim.

- `stackPush` uses the original ordered sparse field cons, with an entry
  containing its type code and address and a continuation holding the old stack.
  `StackPushEquation` recovers the exact object-level equation and introduces
  the same physical graph from that equation.
- `StackPushRead` recovers the actual physical cell reports for the new entry
  and old stack. The same two selectors on the entry expose the binder type
  and the argument address.
- `stackInstance` selects address equality at zero and at nonzero checks the
  core's output for carrier and atomic shape. `ConcreteStackBoundaryRows` proves
  the corresponding four boundary laws. This interface is parameterized by the
  nonempty core and establishes its boundary laws without assuming correctness
  of the nonempty substitution computation.
