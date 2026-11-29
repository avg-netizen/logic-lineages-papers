# Accessibility of constructor coordinate bags

The original fields `ConstructorRows.baseAccessible` and
`ConstructorRows.extrasAccessible` are copied into `BagAccessRows`. Their
source is the combination of finitely many accessible members giving J and
computability implying I in `ordinals.tex`. The base and extras coordinates
and the argument recognizer are those of the frozen bags module. The window
premises (guard equality, joined rules and type split) are the same as those
exported by `exact_HeadLiteralWindowOpenRows`.

The proof uses the constructor bag's exact parser and typed-scratch reports
and reads every scratch member as a scalar carrier, then applies the
window's finite type split. At a listed type, it instantiates the
`argumentsOn` formula with that member and consumes the resulting
computability through the joined `typedComputableToMember` rule. The formula
for I of all members gives J via
`NumberedWindowInternalLiteralJCompleteProof.exact_LiteralParsedJ`, which
supplies its own certified origin split. This is the valid parsed tape
form of the multiset proof, and requires no generation premise for arbitrary
natural codes.
