# Physical beta-target program, version 3

The root payload is tag 6 with no fields. The installed raw machine first
expects the outer root selector, tag 0 with one field carrying that payload,
as specified in `NumberedWindowInternalSparseRawRunRootTargets.rootWitnessTerm`.
Version 1 used the rule payload itself as the raw witness. Version 2
restores the original selector before emitting the edge and hop envelopes.
The `PhysicalRows` and `TargetTyped` statements have identical syntax except
for their namespace and their reference to the corrected program.

`ordinals.tex`, lines 129–140, uses the given beta instance as one
direct application reduct at the codomain. The program tests that physical
hop with the installed one-hop checker and the accepted application with
the installed guarded application. `TargetTyped` uses the exact
`LambdaInvariantRows.targetTyped` premises. This packet does not assume a
substitution congruence theorem for different raw representatives.

Version 3 separates adjacent closing brackets in the nested `Program.composition`
tape and renames the local zero program. This changes only source elaboration.
