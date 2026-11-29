module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2

/-! Versioned repair: the lambda continuation retains the real accepted
application and direct-reduction reports already present at its sole caller.
All common stack/typing predicates and final S1/AllTerms statements are reused. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3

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

open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2

structure SubstitutionRows (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2)
    (c : Nat) (P : StackPrograms) : Prop where
  /-- The window's types contain both components of each listed arrow. -/
  arrowClosed : ∀ σ ρ : Ty, (.arrow σ ρ : Ty) ∈ K → σ ∈ K ∧ ρ ∈ K
  /-- Nothing has depth zero. -/
  depthZero : ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α),
    D A.presentation c Γ (depthAt P z q) → D A.presentation c Γ ⊥
  /-- Every carrier has a positive depth. -/
  depthTotal : ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c q) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (depthAt P (suc n) (q.relabel j)) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal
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
  /-- The instance of a free variable is a free-variable carrier. -/
  instFree : ∀ (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (atom freeSource q) →
    D A.presentation c Γ (instantiated P e q r) →
    D A.presentation c Γ (carrierOn A c r) ∧ D A.presentation c Γ (atom freeSource r)
  /-- The instance of a bottom is a bottom carrier. -/
  instBottom : ∀ (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (atom bottomSource q) →
    D A.presentation c Γ (instantiated P e q r) →
    D A.presentation c Γ (carrierOn A c r) ∧ D A.presentation c Γ (atom bottomSource r)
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
      (u y application ctx result dom cod fn arg sc st after q' r' d e' f a bind body : OTerm β)
      (goal : Formula β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (unary A.scalar (suc z) (r.relabel j)) →
      D A.presentation c Δ (unary A.scalar (suc z) u) →
      D A.presentation c Δ (accepts (windowApp A) (r.relabel j) u application) →
      D A.presentation c Δ (direct A.presentation (windowHop A) c application y) →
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
  /-- The empty stack is the identity on carriers. -/
  instEmpty : ∀ (α : Type) (Γ : List (Formula α)) (q : OTerm α),
    D A.presentation c Γ (carrierOn A c q) →
    D A.presentation c Γ (instantiated P (numeral P.empty) q q)
  /-- The empty stack sends bound variables to bound-variable carriers. -/
  emptyBound : ∀ (α : Type) (Γ : List (Formula α)) (b w : OTerm α),
    D A.presentation c Γ (carrierOn A c b) →
    D A.presentation c Γ (atom P.bound b) →
    D A.presentation c Γ (instantiated P (numeral P.empty) b w) →
    D A.presentation c Γ (carrierOn A c w) ∧ D A.presentation c Γ (atom P.bound w)
  /-- N4, first half: a bound variable passes the neutral test. -/
  boundNeutral : ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (atom P.bound x) → D A.presentation c Γ (atom neutralSource x)
  /-- N4, second half (`BoundStep`): the only direct reduct of a bound variable is a bottom. -/
  boundStep : ∀ (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (atom P.bound x) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (atom bottomSource y)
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
  /-- H3 (L): a typed constructor carrier with computable arguments is computable. -/
  constructorFact : ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedOn A τ x) →
    D A.presentation c Γ (atom P.head x) →
    D A.presentation c Γ (argumentsOn A P x) →
    D A.presentation c Γ (computableOn A τ x)
  /-- B7, function-side half (the frozen open row of `…TypedRowsTargetsV2`). -/
  lambdaReducts : LambdaReducts A L₀ U c

/-- Subject reduction for one raw hop (used only to recover `NeutralReducts`). -/
def DirectPreservesType (A : InstalledWindow S K W) (c : Nat) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedOn A τ x) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (typedOn A τ y)

/-- N4 as a consequence of its two rows: bound variables are computable at every type. -/
def BoundVariablesComputable : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms),
    JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P →
    ∀ (τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type) (Γ : List (Formula α))
      (x : OTerm α),
      D A.presentation c Γ (carrierOn A c x) →
      D A.presentation c Γ (atom P.bound x) →
      D A.presentation c Γ (formula (windowApp A) τ x)

/-- S1 from its rows. -/
def SubstitutionInductionFromRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms),
    JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P → SubstitutionInduction A c P

/-- `TypedCarrierComputability` is S1 at the empty stack. -/
def TypedComputabilityFromSubstitution : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms),
    A.probes.applicationGuard =
      NumberedWindowInternalSparseApplicationFrontend.applicationGuard A.scalar A.least →
    JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P → TypedCarrierComputability A c

/-- The row `NeutralReducts` of `…TypedRowsTargetsV2` from the rows of S1 and subject
reduction. -/
def NeutralReductsFromSubstitution : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms),
    JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P → DirectPreservesType A c →
    NeutralReducts A c

/-- The aligned beta outcome of a typed non-neutral carrier is a typed carrier at the codomain
(map row B3, in the continuation format of `BetaOutcomeAt`). Named, not asserted. -/
def BetaTargetTyped (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat) :
    Prop :=
  ∀ (σ τ : Ty), (.arrow σ τ : Ty) ∈ K → ∀ (α : Type) (Γ : List (Formula α))
    (x u t y : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedOn A (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (accepts (windowApp A) x u t) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c t y) →
    BetaOutcomeAt (sourceBody A.presentation c) Γ A.scalar L₀ A.least U x u y
      (carrierOn A c y ⊓ typedOn A τ y)

/-- The row `LambdaInstances` of `…TypedRowsTargetsV2` from the rows of S1 and `BetaTargetTyped`:
once every typed carrier is computable, so is every aligned beta outcome. -/
def LambdaInstancesFromSubstitution : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (P : StackPrograms),
    JoinedAt A L₀ U c → SubstitutionRows A L₀ U c P → BetaTargetTyped A L₀ U c →
    LambdaInstances A L₀ U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV3
