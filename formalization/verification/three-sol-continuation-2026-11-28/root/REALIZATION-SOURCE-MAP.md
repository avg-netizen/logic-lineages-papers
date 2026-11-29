# Corrected realization statement

The owner requested continued work toward all 167 after the count-history explanation and its
documented sentence correction. Apply that correction as part of completing the numbered row.
The original sentence, manuscript PDF and edition records are preserved in
`manuscript-before-realization-correction/`; previous proof and acceptance bytes stay unchanged.

The existing frozen target is `Paper16RealizationDirectionTargets.BackwardRealization`, an
alias of `NativeRealizationComplete.FullRealization`. The corresponding native closure uses
`RealizationStrictBackward`: if `below t s` and `t` realizes `v`, then `s` realizes `v`.
The other closure clauses are downward semantic-value closure and nonempty countable pointwise
suprema. `FullTypedLambdaFragment` supplies compilation into the closed native syntax, literal
substitution, and the structural fundamental theorem under the ordinary constant/environment
realization hypotheses. Finite strict-chain backward transport retains the proof's last sentence.

Replace only the first sentence of `lem:realization` by:

    Realization passes from a strict predecessor to the term it precedes:
    if $t\cs u$ and $u$ realizes a value, then $t$ realizes it.

The remaining statement and proof are unchanged. The prior counterexample to the former direction
remains valid as a diagnostic and is not imported as a proof of the corrected statement. The new
exact check names the already proved full backward conjunction; it adds no hypothesis or axiom.
Root will adopt the corrected numbered row only after its native gate and the manuscript checks.
