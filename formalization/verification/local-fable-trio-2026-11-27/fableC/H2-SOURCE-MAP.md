# H2/H3 — the lexicographic induction (L) of the constructor case — source map and proof plan

Fable C, 28 November 2026. Serves `lem:arithmetic-accessibility` (`ordinals.tex` 158–183:
"Finally prove that a constructor with computable arguments is computable by the lexicographic
induction (L) … These exhaust the rules."); map rows H2 (head-class and label induction), H3
(constructor fact), with H1 and J1 as inputs. Target: the field `constructorFact` of
`SubstitutionRows` (= `ConstructorFact A c P`).

**Status: statement frozen and compiled; proof NOT written.**
`LogicLineages/NativeModule/PersistentMarking/Paper16AccessibilityMilestoneConstructorInductionTargetsV2.lean`
(receipt `1795849718984752525-2309461`, sha256 in `LEDGER.md`):
`ConstructorFactFromRows : ConstructorRows A c P Q N → ConstructorFact A c P`.

## What is assumed (rows of `ConstructorRows A c P Q N`) — none proved

| Field | Says | Printed source / map row |
| --- | --- | --- |
| `rankTotal` | a constructor carrier has head rank `r` for some `r < N` (meta disjunction) | "finite induction on head classes" |
| `baseTotal`, `extrasTotal` | the base / extra multiset codes exist | — |
| `labelCases` | the label is ω, or finite and below some `n + 1` | "label in ℕ ∪ {ω}" |
| `labelZero` | no label is below `0` | — |
| `baseAccessible`, `extrasAccessible` | `J` of the base / extra multiset of a constructor with computable arguments | J1 (`exact_FinishMultisets`: accessible members ⟹ J) with N6 |
| `belowFinite`, `belowOmega` | `lexBelow x' x` ⊢ one of: smaller rank; same rank, DM-edge on bases; same rank and base, smaller label; same rank and base, label not larger, DM-edge on extras | the order (L) |
| `step` | typed constructor carrier with computable arguments and `smaller x` ⊢ `C_τ(x)` | **H1** and the per-rule paragraph ("The neutral lemma reduces this assertion to its direct reducts. Ordinary marking decreases ω … Bottom is computable. These exhaust the rules."): N1, N7, B7 (fabs), L1 (select) |

`smaller x` = `layer … (lexBelow v x)` = ∀v (carrier v ∧ head v ∧ arguments of v computable ∧
`lexBelow v x` → `typedComputable v`), `typedComputable v` = ⋀_{τ ∈ K} (`typedAt τ v` →
`C_τ(v)`): the induction hypothesis of (L) as one object formula, at all output types ("every
earlier invariant quantifies all later parameters, including the output type").

Not claimed: any row; that programs `Q` with these rows exist; `ConstructorFact`. `step` is
deliberately one row: decomposing it into the eight rule cases of H1 is the next refinement and
needs the explicit rule programs (Fable D2's lane).

## Proof plan for `ConstructorFactFromRows` (to be written; estimated 500 lines, no reading needed beyond the modules named)

Machinery to reuse, all gated: `…SubstitutionInductionSyntaxV2` (`conjunctionIntro/Elim`,
`hyp`, `wk`, `mp`, `impI`, `andL/R/I`, `exfalso`, the `…Subst`/`…Rename` laws),
`…SubstitutionInductionProofV2` (`renamed`, `blockIntro`; `claimAll` is the template for
`natInduction` with a block invariant), `…LambdaInvariantSyntaxV2` (`psi`/`descend`/`psiShape`/
`descendApply`/`psiInstance` are the template for a slice-induction invariant; here the slice is
`odd = true`, edge `edge data true c`, membership `membership true`).

Formula families to add in a Syntax module (each: `Subst`, `Rename`, block instantiation):

1. program-graph atoms `rankIs`, `baseOf`, `extrasOf`, `labelBelow`, `lexBelow`
   (`simp only [_, programSubst, unary/binaryVecSubst, sucSubst, zSubst, numeralSubst]`);
2. `argumentsComputable` (conjunction of blocks in `x`; as `environmentSubst`),
   `typedComputable` (conjunction of implications; `conjunctionOfSubst` + `List.map_map`);
3. `layer rest` generically in `rest`: `(layer rest).subst (emb ∘ ts) = layer (rest.subst (emb ∘
   lift ts))` by `allBlockSubst`, `liftedEmbedding`; `layerApply` by `elimination … 1`;
4. the three layers as instances, with `v` = `.var (.inr 0)`:
   - `θ₂ r mb` := `layer (rankIs r v ⊓ baseOf v mb↑)`,
   - `θ₃ r mb n` := `layer (rankIs r v ⊓ (baseOf v mb↑ ⊓ labelBelow n↑ v))`,
   - `θ₄ top r mb n me` := `layer (rankIs r v ⊓ (baseOf v mb↑ ⊓ (lab top n↑ v ⊓ extrasOf v me↑)))`,
     `lab false n v = labelBelow (suc n) v`, `lab true n v = atom Q.omega v`;
5. descent formulas `descend₂ r mb` := `allOne (edge data true c mb↑ w → θ₂ r w)` and
   `descend₄ top r mb n me` likewise in `me`; shapes by `sliceReplacement` (as `psiShape`);
6. `labAll r mb` := `allOne (θ₃ r mb↑ w)` (all finite labels), used as the label hypothesis in
   the ω case.

Layers, innermost first (each a lemma in one flat context, as `caseAnalysis`/`invariantStep`):

- **`smallerFromIH top`**: from the coordinates of `x` (`rankIs r x`, `baseOf x mb`,
  `lab top n x`, `extrasOf x me`), the meta hypothesis "all constructors of rank `r' < r` with
  computable arguments are computable", and the three object hypotheses `descend₂ r mb`,
  `θ₃ r mb n` (top = false) or `labAll r mb` (top = true), `descend₄ top r mb n me`, derive
  `smaller x`: `blockIntro 1`, then `belowFinite` / `belowOmega`, one hypothesis per case.
- **extras layer**: `∀ me, J(me) → θ₄ top r mb n me` by `actualInternalSliceInduction … true`;
  in the premise, `typedComputable x` by `conjunctionIntro` over `K`, each conjunct by `step`
  with `smallerFromIH`.
- **label layer**: `∀ n, θ₃ r mb n` (given `descend₂ r mb`) by `natInduction` on `n`: zero by
  `labelZero`; successor by `extrasTotal`, `extrasAccessible`, the extras layer at
  `top = false`. Then `labAll` by `universalIntroduction`.
- **base layer**: `∀ mb, J(mb) → θ₂ r mb` by slice induction; in the premise `labelCases`: a
  finite label by the label layer, ω by the extras layer at `top = true` with `labAll`.
- **rank layer**: meta-level strong induction on `r < N` (`Nat.strong_induction_on`):
  `baseTotal`, `baseAccessible`, the base layer.
- **closing**: `rankTotal`, then `conjunctionElim` at the type of `x`.

No arithmetic beyond the rows enters; the joined rules are not needed.
