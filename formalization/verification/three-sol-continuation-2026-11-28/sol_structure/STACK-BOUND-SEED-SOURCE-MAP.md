# Simultaneous bound substitution seed source map

The structural-induction paragraph in
../16-persistent-marking-termination-ordering/sections/ordinals.tex uses the extended environment
after the binder argument is pushed. The formal source is the pushBound row in
Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 and its exact physical push
in Paper16AccessibilityMilestoneStructuralStackTargetsV2. The new fronts
follow the bound clauses of Paper16AccessibilityMilestoneStructuralStackRawTargetsV1
at depth zero: index zero reads the newest raw argument and a successor index
consults the remaining stack on the predecessor-bound raw seed.

These are reports about execution graphs of literal ASTs. The predecessor rebuilds
both raw fields through the stored sparse bound recognizer and predecessor.
BoundAddressCore connects these same seed branches to the existing selected
raw/context/least checks. The whole pushBound induction row also needs typed carrier
least and old-context transport, which the present raw-seed targets do not assert.
