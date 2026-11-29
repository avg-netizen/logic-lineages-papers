# Prose and Lean reconciliation — 29 November 2026

Two outstanding prose discrepancies were repaired. Paper 02's consumer
corollary had a broader input domain than its proof; it now explicitly
states the positive-exponential fragment actually covered. Paper 12's
displayed counterexample used a different literal sentence code from its
selector version; the paper now includes the common-knowledge transport
proof already present in Lean. Both corrected PDFs were rebuilt.

This pass follows the recorded discrepancies, frozen comparator scopes and
the corresponding manuscript arguments. It is not a new line-by-line
mathematical verification of every prose assertion. Source guides that still
described the five current papers as unported were brought up to date.

## New prose repairs

### Paper 02: finite values do not imply the exponential syntax

The old `cor:consumers` claimed decisions for arbitrary finite-valued
ordinal/O-vectors. Its proof only invoked the positive exponential scalar
identity and unary comparison algorithms. Collapse terms can also have
finite values; no translation eliminating them was supplied. The
[formalization's source-scope record](formalization/EXTERNAL-CONTINUATION-2026-10-30.md)
and the pending row of `TARGETS.json` explicitly identified this gap.

The [corrected corollary and proof](02-exponential-comparison/paper.tex)
require each actual component to be in the paper's language `F_d`, with
zero padding beyond the vector length. The proof spells out weak comparison
in every component, strictness at component zero, the finitely many norm
tests against component zero, and closure under the stated affine
substitution. The scalar identity, unary comparison and hardness theorems
are unchanged. The broader corollary is withdrawn, not proved false.

The [baseline](formalization/verification/prose-reconciliation-2026-11-29/BASELINE.json)
preserves its original statement and unresolved-scope metadata. The old broad
`Paper02FiniteVectorConsumerTargets` comparator is preserved unchanged.
The corrected consumer remains **pending formal acceptance**: no new
frozen comparator or native proof is claimed by this prose repair.

### Paper 12: retain the two actual sentence codes

The displayed sentence omits the redundant `x=x` selector guard. It is
provably equivalent to `theta_top`, but it does not have the same code.
The old prose passed directly from the selector classification to a
common-knowledge assertion at the simplified sentence's code.

The [completed proof](12-common-knowledge-necessitation/paper.tex) first
derives chosen-CK implication transport. For an ordinary D-theorem
`sigma → tau`, put `delta = CK_A(sigma) → CK_A(tau)`. Under
`Pr_D(delta)` and `CK_A(sigma)`, selected reflection and distribution
give both fixed-point conjuncts for `CK_A(tau)`. Discharge the assumptions
and apply Löb. Apply this construction to both directions of the ordinary
equivalence between the two literal counterexample sentences.

This is the route of the existing
[chosen-CK transport proof](formalization/LogicLineages/ComputabilityKnowledge/CertifiedSourceProvabilityCompletion/Continuation20261117/ChosenCommonKnowledgeTransport/ImplicationProof.lean)
and [literal counterexample collapse](formalization/LogicLineages/ComputabilityKnowledge/CertifiedSourceProvabilityCompletion/Continuation20261117/LiteralCommonKnowledgeCounterexample/CollapseProof.lean),
with the same original presentation supplied by
[SameSourceLiteralCounterexample](formalization/LogicLineages/ComputabilityKnowledge/CertifiedSourceProvabilityCompletion/Continuation20261117/SameSourceLiteralCounterexample/Proof.lean).
No sentence codes are identified and no necessitation rule is applied to an
assumption. All six numbered statements, their accepted declarations and
frozen comparators are unchanged.

## Recorded discrepancies already reconciled

| Issue | Prose disposition checked |
| --- | --- |
| Paper 03's cotree-containment transfer | The [current decision proof](03-joint-embedding-finite-forests/decision.tex) uses ranked-tree ideals and exact graph images, with association/permutation states and Presburger inclusion. It does not use either refuted literal transfer. The [source guide](03-joint-embedding-finite-forests/SOURCES.md) states the boundary. |
| Original scalar partial and free-subtree strict inequalities | The [Paper 17 source proof](17-permitted-control-canonical-comparison/sections/source.tex) gives the weak scalar inequality, the two equality counterexamples and a first-free-positive-subtree proof with the original abstraction multiplier. These replace the unnecessary strict estimates. |
| Literal bracketing and source reserve | The [Paper 19 ground-transport proof](19-source-expressivity-and-control-sensitivity/sections/realization.tex) handles both associations, proving reserve nondecrease rather than the false universal extra-two claim. The concrete policy distinction is retained. |
| The old Paper 06 relation's failed composition | The [archived status](archive/comparison-editions-pre-2026-11-17/06-godel-t-termination-ordering/STATUS.md) explicitly withdraws the stable-pair claim for those local rules. [Paper 16](16-persistent-marking-termination-ordering/SOURCES.md) changes the relation by persistent marking. It does not claim to prove the old relation stable or to refute Kop's published theorem. The archive remains historical evidence. |
| Generic coherent family versus actual fixed point | [Paper 16's structural-interpretation lemma](16-persistent-marking-termination-ordering/sections/decision.tex) explicitly requires the actual fixed point for full-application correspondence, includes the bottom-family counterexample and avoids an unconditional currying law. |
| Paper 16 realization direction | The [28 November correction](formalization/verification/three-sol-continuation-2026-11-28/root/REALIZATION-SOURCE-MAP.md) already changed the statement to backward transport, matching the beta argument and checked `BackwardRealization` interface. The previous false direction is preserved separately. |
| Kernel predecessor and invalid signed children | [Paper 18's block recursion](18-standard-control-comparison/sections/polynomial-arithmetic.tex) explicitly takes the predecessor below the limit part, gives the genuine signed domain, and restricts signed child recursion to `d ≥ 3` or `j ≥ 0`; degree two with negative offset uses the separate quadratic formula. The three historical Paper 08 source-issue records already identify the explicit correction. |
| Strict range estimate | [Paper 18's source guide](18-standard-control-comparison/SOURCES.md) and range-cell development retain the sufficient nonstrict range bound rather than the old strict one. |
| Policy-program uniformity missing from an earlier Lean comparator | The [follow-up review](formalization/verification/github-round2-review-2026-11-22/P17-UNIFORMITY-REVIEW.md) checks the stronger supplied-program and joint near-control clauses. Lean was strengthened to match the paper; the prose effectiveness claim was not weakened. |
| Descent coefficient, norm orbit and Cartier field | [Paper 20](20-controlled-descents-and-cartier-observers/SOURCES.md) includes the final finite coefficient, distinguishes the actual norm orbit from the adjacent-input surrogate, and uses finite-field inputs for eventual cycling. Its complete-profile proof includes all poles and both selectors; tuple-period obstructions are not stated as scalar nonperiodicity. |
| Paper 01 socle correction | The displayed map from `S_xi^*/S_(xi+1)` in its [extension proof](01-scott-complexity-abelian-p-groups/paper.tex) agrees with the actual correction-map kernel and nonsurjectivity/proper-element interfaces. The prose already uses roots at the required filtration stages and finite headroom at limit cuts; no new repair was identified there. |

## Verification and remaining scope

The [validation record](formalization/verification/prose-reconciliation-2026-11-29/VALIDATION.json)
checks statement preservation, source pins, document builds and edition hashes.
The changed pages are Paper 02 page 8 and Paper 12 page 5. Both PDFs also
pass isolated cached-resource builds with identical extracted text, resolved
references/citations and embedded fonts; both pages were visually inspected.
Their previous preparation records remain nested in `VERIFICATION.json`.

The current five-paper register remains **167 checked /0 pending /167**,
byte for byte unchanged. All its 42 mathematical source-file pins are
unchanged. The separate historical register retains **178 checked,
2 inherited and 9 pending /189**. Only the already-pending Paper 02 consumer
statement changes scope; the other 188 historical numbered statements are
preserved. Paper 12 receives a proof completion, with no new numbered lemma.
No Lean source, frozen target or accepted declaration changes in this pass,
and no new Lean compilation or full-root/CI build is claimed.
