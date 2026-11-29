module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2

/-! Frozen targets: the lambda fact (map row B7 of
`verification/local-fable-trio-2026-11-27/fableB3/TYPED-COMPUTABILITY-MAP.md`) with its instance
premise as an object formula, and the function-side row `LambdaReducts` of
`…TypedRowsTargetsV2` as a derivation from named arithmetic rows (Fable C, 28 November 2026;
source map `verification/local-fable-trio-2026-11-27/fableC/B7-SOURCE-MAP.md`).

Printed (`ordinals.tex`, proof of `lem:arithmetic-accessibility`): "The lambda fact is also
needed. Suppose every computable instance `V[x:=U]` is computable. Substituting a fresh variable
first gives `I(V)`. Induct on this accessibility while retaining the universal instance premise.
The direct reducts of `(λx.V)U` are its given beta instance, a function-side body reduct, or
bottom. For a body reduct, substitution takes a raw step to a raw path or equality … Downward
closure and the induction hypothesis therefore make every reduct computable. The neutral
argument gives the application and hence the lambda."

Internal form.

* `betaTarget bt x u w` — the program graph "`w` is the address of the beta instance of the
  lambda address `x` at the argument address `u`". The program `bt` is a parameter; the rows
  `outcomeTarget` / `targetOutcome` tie it to the aligned beta outcome of
  `BetaOutcomeAt` (`unary`, `parsedApplicationInputs`, `AlignedBetaRow`).
* `instancesFormula p bt σ τ x` — the instance premise as an object formula:
  `∀ u w (C_σ(u) ∧ betaTarget x u w → C_τ(w))`.
* The induction is slice induction on `I(w)` for the instance `w` of the lambda at a
  *variable* (the printed "substituting a fresh variable first gives `I(V)`"), not on `I` of
  the lambda, which is not available before the fact is proved (map row B5). Invariant, in the
  proof module: `∀ x u` (typed non-neutral carrier `x`, free-variable carrier `u`,
  `betaTarget x u w`, `instancesFormula x` → `C_{σ→τ}(x)`).

`LambdaInvariantRows` names the arithmetic: B6 (`lambdaStep`), B8 at a variable and in general
(`variableInstanceStep`, `instanceStep`), N7 on carriers (`downward`), B3 (`targetTyped`), the
existence of an instance at a variable (`variableTarget`, the internal B5) and the two bridges.
None is asserted. Not claimed: any row, that a program `bt` with these rows exists,
`LambdaReducts`, `TypedCarrierComputability`, `AllTerms`. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier edge)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.SourcePresentation (Data sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalAtomicRefinement (bottomSource freeSource)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalLiteralBetaOperandAlignmentProof (AlignedBetaRow)
open NumberedWindowInternalLiteralJoinedBetaOutcomeProof (BetaOutcomeAt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)

/-- `w` is the address of the beta instance of the lambda address `x` at the argument `u`. -/
def betaTarget (bt : Program 3) {α : Type} (x u w : OTerm α) : Formula α :=
  programGraph bt (suc z) ![x, u, w]

/-- Matrix of the object instance premise: argument `u` (index 0), instance `w` (index 1). -/
def instancesMatrix (p bt : Program 3) (σ τ : LogicLineages.OrdinalComparison.Source.Ty)
    {α : Type} (x : OTerm α) : Formula (α ⊕ Fin 2) :=
  (formula p σ (.var (.inr 0)) ⊓
    betaTarget bt (x.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))).imp
    (formula p τ (.var (.inr 1)))

/-- The instance premise of the lambda fact as an object formula: every beta instance of `x`
at an argument computable at `σ` is computable at `τ`. -/
def instancesFormula (p bt : Program 3) (σ τ : LogicLineages.OrdinalComparison.Source.Ty)
    {α : Type} (x : OTerm α) : Formula α :=
  allBlock (instancesMatrix p bt σ τ x)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The named arithmetic rows of the lambda fact. In every field `x` is a carrier typed at
`σ → τ` that fails the neutral test (the lambda class of `…TypedRowsTargetsV2`). -/
structure LambdaInvariantRows (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (bt : Program 3) : Prop where
  /-- Bridge: every aligned beta outcome of an accepted application of `x` is a beta target. -/
  outcomeTarget : ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x u t y : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (accepts (windowApp A) x u t) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c t y) →
    BetaOutcomeAt (sourceBody A.presentation c) Γ A.scalar L₀ A.least U x u y
      (betaTarget bt x u y)
  /-- Bridge: a beta target is the aligned beta outcome of a direct reduct of an accepted
  application. -/
  targetOutcome : ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x u w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (betaTarget bt x u w) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (t ctx result dom cod fn arg sc st after q r d e f a bind body : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (accepts (windowApp A) (x.relabel j) (u.relabel j) t) →
      D A.presentation c Δ (direct A.presentation (windowHop A) c t (w.relabel j)) →
      D A.presentation c Δ (unary A.scalar (suc z) (x.relabel j)) →
      D A.presentation c Δ (unary A.scalar (suc z) (u.relabel j)) →
      D A.presentation c Δ
        (parsedApplicationInputs (x.relabel j) (u.relabel j) ctx result dom cod fn arg) →
      AlignedBetaRow L₀ A.least U (sourceBody A.presentation c) Δ
        ctx dom cod fn arg sc st after q r d e f a bind body (w.relabel j) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- B3: a beta target of `x` is a carrier typed at the codomain. -/
  targetTyped : ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x u w : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (betaTarget bt x u w) →
    D A.presentation c Γ (carrierOn A c w) ∧
      D A.presentation c Γ (typedAt (chosenH A.probes W) τ w)
  /-- B5 (existence half): `x` has a beta target at some free-variable carrier. -/
  variableTarget : ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (u w : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (carrierOn A c u) →
      D A.presentation c Δ (atom freeSource u) →
      D A.presentation c Δ (betaTarget bt (x.relabel j) u w) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- B6: a direct reduct of `x` is a bottom, or again typed at `σ → τ` and non-neutral. -/
  lambdaStep : ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x y : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c (atom bottomSource y :: Γ) goal →
    D A.presentation c
      ((atom neutralSource y).not :: typedAt (chosenH A.probes W) (.arrow σ τ) y :: Γ) goal →
    D A.presentation c Γ goal
  /-- B8 at a variable: a function-side step moves the beta target at a free variable along
  a genuine positive path (no step is lost under a variable). -/
  variableInstanceStep : ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x y u w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (atom neutralSource y).not →
    D A.presentation c Γ (carrierOn A c u) →
    D A.presentation c Γ (atom freeSource u) →
    D A.presentation c Γ (betaTarget bt x u w) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (w' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (betaTarget bt (y.relabel j) (u.relabel j) w') →
      D A.presentation c Δ (edge A.presentation false c (w.relabel j) w') →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- B8 (round-6 M6): every beta target of a non-neutral direct reduct `y` of `x` is equal to,
  or a positive-path descendant of, the beta target of `x` at the same argument. -/
  instanceStep : ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x y u w' : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (atom neutralSource y).not →
    D A.presentation c Γ (betaTarget bt y u w') →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (w : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (betaTarget bt (x.relabel j) (u.relabel j) w) →
      D A.presentation c Δ
        (eqn (w'.relabel j) w ⊔ edge A.presentation false c w (w'.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- N7 on carriers: computability of a typed carrier passes to its positive-path
  descendants. -/
  downward : ∀ (τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (w w' : OTerm α),
    D A.presentation c Γ (carrierOn A c w) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) τ w) →
    D A.presentation c Γ (formula (windowApp A) τ w) →
    D A.presentation c Γ (edge A.presentation false c w w') →
    D A.presentation c Γ (formula (windowApp A) τ w')

/-- The lambda fact with the instance premise as an object formula. -/
def ObjectLambdaFact (A : InstalledWindow S K W) (c : Nat) (bt : Program 3) : Prop :=
  ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type) (Γ : List (Formula α))
    (x : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (instancesFormula (windowApp A) bt σ τ x) →
    D A.presentation c Γ (formula (windowApp A) (.arrow σ τ) x)

/-- B7 from its rows, object form. -/
def ObjectLambdaFactFromRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (bt : Program 3),
    A.probes.applicationGuard =
      NumberedWindowInternalSparseApplicationFrontend.applicationGuard A.scalar A.least →
    JoinedAt A L₀ U c → LambdaInvariantRows A L₀ U c bt → ObjectLambdaFact A c bt

/-- The frozen open row `LambdaReducts` of `…TypedRowsTargetsV2` from the rows. -/
def LambdaReductsFromRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (bt : Program 3),
    A.probes.applicationGuard =
      NumberedWindowInternalSparseApplicationFrontend.applicationGuard A.scalar A.least →
    JoinedAt A L₀ U c → LambdaInvariantRows A L₀ U c bt → LambdaReducts A L₀ U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantTargetsV2
