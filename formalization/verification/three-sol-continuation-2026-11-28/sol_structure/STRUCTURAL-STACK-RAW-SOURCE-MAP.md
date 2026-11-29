# Simultaneous raw substitution

Source: `ordinals.tex`, lines 183–187, structural induction under computable
substitution. The raw operation follows `NumberedWindowSyntax.substitute`
and `substituteArgs`: free and bottom terms retain their codes, the bound
slot either stays under the current protected depth, receives the shifted
argument at its relative index, or has its index lowered by the stack
length. The constructor labels and original annotations are unchanged.
Base and extra lists are traversed in their original order. The body of a
lambda uses the next offset, and both auxiliary operands use the same offset.

The intermediate table and list-row code are the existing shift/singleton
PR architecture, with the bound case reading the whole typed stack. Stack
cells and argument addresses use the exact sparse field codec selected in
`Paper16AccessibilityMilestoneStructuralStackTargetsV2`. This packet supplies
the compiled raw seed computation; lexical validation, least selection, the
open object laws and the source-to-numeric commutation theorem remain separate.
