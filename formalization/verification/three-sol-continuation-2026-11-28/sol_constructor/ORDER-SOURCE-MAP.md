# Constructor lexicographic comparison

`ordinals.tex` order (L) and each use of an earlier invariant fix the
four coordinates. `BelowRows` copies `ConstructorRows.belowFinite` and
`ConstructorRows.belowOmega` without textual changes. The rank is a
natural, the base and extras are codes in the installed multiset slice,
and a label is an ordinary ω header or a numbered header with its raw
finite field. The concrete comparison checks strict rank, strict base,
strict label and strict extras in that order. Later cases test equality
of each earlier coordinate. Finite labels are strictly below ω. Two
finite labels are equal only when their actual stored values agree.

For base/extras, `scanWitness` enumerates certificates below a selected
primitive-recursive fuel, yielding a natural witness candidate. The
multiset branch always reruns the installed direct checker on that
candidate and the exact source/target coordinate codes. The comparison
soundness rows hold uniformly in the fuel programs. The later use in
constructor-step induction must additionally prove acceptance for every
earlier pair used by its per-rule argument, including sufficient fuel
where strict multiset replacement is required.
