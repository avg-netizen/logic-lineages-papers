module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAccessTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundStepTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaStepTargetsV2

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorInductionTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundNeutralTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2

/-! Frozen 28 November 2026: one concrete stack/head/argument/coordinate/beta
program tuple, with exactly the thirteen OpenRows fields not yet supplied by
its checked constructors. Every retained field is copied verbatim from the
frozen OpenRows structure; no conclusion is replaced by a new premise.
This is an integration interface, not a proof of the remaining fields. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open ID1Completion.SourcePresentation (Data sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalAtomicRefinement (bottomSource freeSource)
open NumberedWindowInternalProbeTargets (typedAt typeCode)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalLiteralBetaOperandAlignmentProof (AlignedBetaRow)
open NumberedWindowInternalLiteralJoinedBetaOutcomeProof (BetaOutcomeAt)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow TypedCarrierComputability)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2
open ID1Completion.InternalAccessibilityRules (carrier edge membership)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.SourcePresentation (Data)
open NumberedWindowComputabilityFormulaTargets (formula)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalProbeTargets (typedAt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
open ID1Completion.InternalAccessibilityRules (carrier edge)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open Paper16AccessibilityMilestoneTargetsV2 (TypedCarrierComputability AllTerms)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2 (boundSource)
open Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2 (GeneralSeedLeast)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

open NumberedWindowArithmeticTyCode (encodeTy)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (structuralStack)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
  (constructorHead headRank headRankBound constructorLabel ordinaryHeader)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
  (constructorArgument coordinateBag)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram)
open Paper16AccessibilityMilestoneBoundStepTargetsV2 (BoundStep)
open Paper16AccessibilityMilestoneLambdaStepTargetsV2 (LambdaStep)
open Paper16AccessibilityMilestoneOpenRowsTargetsV2 (OpenRows)
open Paper16AccessibilityMilestoneTargetsV2 (CarrierTypingCases)

/-- The original guarded stack front, raw depth, and concrete constructor arguments. -/
def selectedStack (A : InstalledWindow S K W) (core : Program 3) : StackPrograms :=
  structuralStack A.scalar core constructorHead
    (constructorArgument A.scalar A.least (K.map encodeTy))

/-- The concrete rank/label and duplicate-preserving address bags. Only the
lexicographic comparison program remains an input at this stage. -/
def selectedConstructors (A : InstalledWindow S K W) (below : Program 2) : ConstructorPrograms where
  rank := headRank S K
  base := coordinateBag A.scalar A.least (K.map encodeTy) false
  extras := coordinateBag A.scalar A.least (K.map encodeTy) true
  label := constructorLabel
  omega := ordinaryHeader
  below := below

/-- The thirteen exact residual fields; all other OpenRows fields have
concrete suppliers at selectedStack/selectedConstructors/betaProgram. -/
structure RemainingRows (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (P : StackPrograms) (Q : ConstructorPrograms) (N : Nat) (bt : Program 3) : Prop where
  /-- D1 (with D2, D3 for applications). A typed carrier of depth `n + 1` is a free variable,
  a bottom, a bound variable, a constructor, a lambda (only at an arrow type), or an accepted
  application of typed carriers of depth `n`. -/
  shape : ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (n q : OTerm α)
      (goal : Formula α),
    D A.presentation c Γ (depthAt P (suc n) q) →
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (typedOn A τ q) →
    D A.presentation c (atom freeSource q :: Γ) goal →
    D A.presentation c (atom bottomSource q :: Γ) goal →
    D A.presentation c (atom P.bound q :: Γ) goal →
    D A.presentation c (atom P.head q :: Γ) goal →
    (∀ σ ρ : Ty, τ = .arrow σ ρ →
      D A.presentation c ((atom neutralSource q).not :: Γ) goal) →
    (∀ σ : Ty, (.arrow σ τ : Ty) ∈ K →
      ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (x u : OTerm β),
        (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
        D A.presentation c Δ (depthAt P (n.relabel j) x) →
        D A.presentation c Δ (carrierOn A c x) →
        D A.presentation c Δ (typedOn A (.arrow σ τ) x) →
        D A.presentation c Δ (depthAt P (n.relabel j) u) →
        D A.presentation c Δ (carrierOn A c u) →
        D A.presentation c Δ (typedOn A σ u) →
        D A.presentation c Δ (accepts (windowApp A) x u (q.relabel j)) →
        D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- Substitution commutes with application: the instance of an accepted application is the
  accepted application of the instances. -/
  instApplication : ∀ (σ τ : Ty), (.arrow σ τ : Ty) ∈ K →
      ∀ (α : Type) (Γ : List (Formula α)) (e x u q r : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedOn A (.arrow σ τ) x) →
    D A.presentation c Γ (carrierOn A c u) →
    D A.presentation c Γ (typedOn A σ u) →
    D A.presentation c Γ (accepts (windowApp A) x u q) →
    D A.presentation c Γ (instantiated P e q r) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (rx ru : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (instantiated P (e.relabel j) (x.relabel j) rx) →
      D A.presentation c Δ (instantiated P (e.relabel j) (u.relabel j) ru) →
      D A.presentation c Δ (accepts (windowApp A) rx ru (r.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- Substitution under a binder. The instance `r` of a lambda address `q` of depth `n + 1` is
  again a typed non-neutral carrier, and every aligned beta outcome `y` of `r` at an argument
  `u` is the instance, by the stack with `u` pushed, of a typed carrier `b` of depth `n` (the
  body of `q` in the pushed context). -/
  instLambda : ∀ (σ ρ : Ty), (.arrow σ ρ : Ty) ∈ K →
      ∀ (α : Type) (Γ : List (Formula α)) (n e q r : OTerm α),
    D A.presentation c Γ (depthAt P (suc n) q) →
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (typedOn A (.arrow σ ρ) q) →
    D A.presentation c Γ (atom neutralSource q).not →
    D A.presentation c Γ (instantiated P e q r) →
    (D A.presentation c Γ (carrierOn A c r) ∧
      D A.presentation c Γ (typedOn A (.arrow σ ρ) r) ∧
      D A.presentation c Γ (atom neutralSource r).not) ∧
    ∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (u y ctx result dom cod fn arg sc st after q' r' d e' f a bind body : OTerm β)
      (goal : Formula β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (unary A.scalar (suc z) (r.relabel j)) →
      D A.presentation c Δ (unary A.scalar (suc z) u) →
      D A.presentation c Δ
        (parsedApplicationInputs (r.relabel j) u ctx result dom cod fn arg) →
      AlignedBetaRow L₀ A.least U (sourceBody A.presentation c) Δ
        ctx dom cod fn arg sc st after q' r' d e' f a bind body y →
      (∀ (γ : Type) (k : β → γ) (Ω : List (Formula γ)) (b s : OTerm γ),
        (∀ φ ∈ Δ, φ.relabel k ∈ Ω) →
        D A.presentation c Ω (depthAt P ((n.relabel j).relabel k) b) →
        D A.presentation c Ω (carrierOn A c b) →
        D A.presentation c Ω (typedOn A ρ b) →
        D A.presentation c Ω
          (pushed P (formulaType σ) (u.relabel k) ((e.relabel j).relabel k) s) →
        D A.presentation c Ω (instantiated P s b (y.relabel k)) →
        D A.presentation c Ω (goal.relabel k)) →
      D A.presentation c Δ goal
  /-- The pushed stack on bound variables: the newest position goes to the pushed argument
  (only at the pushed type), every other position to what the old stack gives some bound
  variable of the same type. -/
  pushBound : ∀ (σ ρ : Ty), σ ∈ K → ρ ∈ K →
      ∀ (α : Type) (Γ : List (Formula α)) (u e s b w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (pushed P (formulaType σ) u e s) →
    D A.presentation c Γ (carrierOn A c b) →
    D A.presentation c Γ (atom P.bound b) →
    D A.presentation c Γ (typedOn A ρ b) →
    D A.presentation c Γ (instantiated P s b w) →
    (ρ = σ → D A.presentation c (eqn w u :: Γ) goal) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (b' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (carrierOn A c b') →
      D A.presentation c Δ (atom P.bound b') →
      D A.presentation c Δ (typedOn A ρ b') →
      D A.presentation c Δ (instantiated P (e.relabel j) b' (w.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- Substitution on a constructor: the instance is a typed constructor carrier, and each of
  its typed arguments is the instance of a typed carrier of depth `n` (an argument of the
  source). -/
  instHead : ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (n e q r : OTerm α),
    D A.presentation c Γ (depthAt P (suc n) q) →
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (typedOn A τ q) →
    D A.presentation c Γ (atom P.head q) →
    D A.presentation c Γ (instantiated P e q r) →
    (D A.presentation c Γ (carrierOn A c r) ∧
      D A.presentation c Γ (typedOn A τ r) ∧
      D A.presentation c Γ (atom P.head r)) ∧
    ∀ (σ : Ty), σ ∈ K → ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a : OTerm β)
      (goal : Formula β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (argumentOf P (r.relabel j) a) →
      D A.presentation c Δ (typedOn A σ a) →
      (∀ (γ : Type) (k : β → γ) (Ω : List (Formula γ)) (b : OTerm γ),
        (∀ φ ∈ Δ, φ.relabel k ∈ Ω) →
        D A.presentation c Ω (depthAt P ((n.relabel j).relabel k) b) →
        D A.presentation c Ω (carrierOn A c b) →
        D A.presentation c Ω (typedOn A σ b) →
        D A.presentation c Ω
          (instantiated P ((e.relabel j).relabel k) b (a.relabel k)) →
        D A.presentation c Ω (goal.relabel k)) →
      D A.presentation c Δ goal
  /-- The order (L) below a constructor with a finite label: smaller head rank; or the same
  rank and a multiset-smaller base; or the same rank and base and a smaller label; or the same
  rank and base, a label not larger, and a multiset-smaller extra list. -/
  belowFinite : ∀ (r : Nat), r < N → ∀ (α : Type) (Γ : List (Formula α))
      (x x' mb n me : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (rankIs Q r x) → D A.presentation c Γ (baseOf Q x mb) →
    D A.presentation c Γ (labelBelow Q (suc n) x) → D A.presentation c Γ (extrasOf Q x me) →
    D A.presentation c Γ (carrierOn A c x') → D A.presentation c Γ (atom P.head x') →
    D A.presentation c Γ (lexBelow Q x' x) →
    (∀ r' : Nat, r' < r → D A.presentation c (rankIs Q r' x' :: Γ) goal) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mb' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) mb') →
      D A.presentation c Δ (edge A.presentation true c (mb.relabel j) mb') →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c ((rankIs Q r x' ⊓ (baseOf Q x' mb ⊓ labelBelow Q n x')) :: Γ) goal →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (me' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) (mb.relabel j)) →
      D A.presentation c Δ (labelBelow Q (suc (n.relabel j)) (x'.relabel j)) →
      D A.presentation c Δ (extrasOf Q (x'.relabel j) me') →
      D A.presentation c Δ (edge A.presentation true c (me.relabel j) me') →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- The order (L) below a constructor with label ω: as `belowFinite`, with every finite label
  smaller than ω. -/
  belowOmega : ∀ (r : Nat), r < N → ∀ (α : Type) (Γ : List (Formula α))
      (x x' mb me : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (rankIs Q r x) → D A.presentation c Γ (baseOf Q x mb) →
    D A.presentation c Γ (atom Q.omega x) → D A.presentation c Γ (extrasOf Q x me) →
    D A.presentation c Γ (carrierOn A c x') → D A.presentation c Γ (atom P.head x') →
    D A.presentation c Γ (lexBelow Q x' x) →
    (∀ r' : Nat, r' < r → D A.presentation c (rankIs Q r' x' :: Γ) goal) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mb' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) mb') →
      D A.presentation c Δ (edge A.presentation true c (mb.relabel j) mb') →
      D A.presentation c Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) (mb.relabel j)) →
      D A.presentation c Δ (labelBelow Q n' (x'.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (me' : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) → D A.presentation c Δ (rankIs Q r (x'.relabel j)) →
      D A.presentation c Δ (baseOf Q (x'.relabel j) (mb.relabel j)) →
      D A.presentation c Δ (atom Q.omega (x'.relabel j)) →
      D A.presentation c Δ (extrasOf Q (x'.relabel j) me') →
      D A.presentation c Δ (edge A.presentation true c (me.relabel j) me') →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
  /-- The constructor step (map row H1 with the per-rule arguments): a typed constructor
  carrier with computable arguments is computable if every constructor carrier with computable
  arguments below it is. -/
  constructorStep : ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (typedOn A τ x) →
    D A.presentation c Γ (atom P.head x) → D A.presentation c Γ (argumentsOn A P x) →
    D A.presentation c Γ (smallerOn A c P Q x) →
    D A.presentation c Γ (computableOn A τ x)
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

def SelectedOpenRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (core : Program 3) (below : Program 2),
    A.probes.applicationGuard = windowApp A → JoinedAt A L₀ U c → CarrierTypingCases A c →
    BoundStep A c → LambdaStep A c →
    RemainingRows A L₀ U c (selectedStack A core) (selectedConstructors A below)
      (headRankBound S K) (betaProgram A U) →
    OpenRows A L₀ U c (selectedStack A core) (selectedConstructors A below)
      (headRankBound S K) (betaProgram A U)

def SelectedAllTerms : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (core : Program 3) (below : Program 2),
    DecisionSourceUniverse.Closed K →
    A.probes.applicationGuard = windowApp A → JoinedAt A L₀ U c → CarrierTypingCases A c →
    BoundStep A c → LambdaStep A c → GeneralSeedLeast A c →
    (TypedCarrierComputability A c → AllTerms A c) →
    RemainingRows A L₀ U c (selectedStack A core) (selectedConstructors A below)
      (headRankBound S K) (betaProgram A U) → AllTerms A c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV2
