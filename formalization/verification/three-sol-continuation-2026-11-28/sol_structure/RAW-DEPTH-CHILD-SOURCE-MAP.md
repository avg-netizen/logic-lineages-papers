# Structural induction raw child bounds

Source: `16-persistent-marking-termination-ordering/sections/ordinals.tex`, proof of
`lem:arithmetic-accessibility`, lines 183–187 (structural induction under a
computable substitution), with the same proof's least representative choice
at lines 71–76. The frozen arithmetic consumer is
`Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2.SubstitutionRows`
(`shape`, `instLambda`, `instHead`). Those rows use source depth `n+1` and
child depth `n`.

- `DepthAtRawCoordinate` opens the selected depth program at a held raw
  coordinate graph without quantifying away the original address.
- `FilteredLeastRawBound` erases the installed least decorators on an actual
  success, then uses the packed least's retention of the original seed.
- `PackedRawFieldBound` applies to the function and argument fields of
  tag 6 and to the body field of tag 2. `PackedRawListFieldBound` applies
  inside a constructor base or extra list field.
- `FilteredLeastChildDepth` combines the genuine least run, the strict raw
  seed-to-parent bound, and the parent's successor depth.
  `FilteredLeastPackedChildDepth` also accepts the decoded parent equation
  and the literal field membership.

This packet supplies the depth inequalities. The carrier decoding,
typedness, application guard introduction and substitution graphs are
separate inputs to the structural rows.
