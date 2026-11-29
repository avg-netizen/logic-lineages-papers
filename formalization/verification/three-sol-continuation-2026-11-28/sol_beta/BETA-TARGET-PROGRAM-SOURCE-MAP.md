# Physical beta-target program and target typing

The proof of `lem:arithmetic-accessibility` in
`../16-persistent-marking-termination-ordering/sections/ordinals.tex`, lines 129–140, uses
the actual beta instance of an accepted application as a direct reduct at the codomain.
`Paper16AccessibilityMilestoneBetaTargetProgramTargetsV1` selects an executable
`Program 3` for the literal least operands. It calculates the application address using
the installed selected least at the raw application seed. It tests the installed guarded
application at that address, and the actual physical hop with a literal root tag 6
witness and raw singleton instance from those operands.

`PhysicalRows` retains the accepted application and the direct step on exactly the
same input addresses. `TargetTyped` is the original `LambdaInvariantRows.targetTyped`
field with only the program parameter instantiated. Its derivation uses
`exact_ApplicationResultTyped`, the same-type fields of the physical hop, the joined
direct-carrier row and the installed carrier typing cases.

The dependence on the literal least operands matters for the remaining bridges.
An arbitrary aligned row can act on different representatives. The existing
`functionClass` and `argumentClass` reports alone do not identify the raw substitution
output or its least report with that of the literal computation. The frozen
`outcomeTarget`, `targetOutcome` and `variableTarget` remain separate goals.
