module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof

/-! The exact neutral reduction of constructor induction (L). The selected
constructor recognizer is opened at the same physical address. The
constructor induction hypothesis can be instantiated on an earlier
constructor, and all direct reducts suffice for the exact step field. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinement (bottomSource)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn lexBelow)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms carrierOn typedOn computableOn argumentsOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt windowHop)

def ConstructorHeadReport : Prop :=
  ∀ (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    Nonempty (Derivation body Γ (atom constructorHead x)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (tag : Nat) (raw : OTerm β),
      tag = 4 ∨ tag = 5 →
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation body Δ (unary rawLeast raw (x.relabel j))) →
      Nonempty (Derivation body Δ (unary cellHead (numeral tag) raw)) →
      Nonempty (Derivation body Δ (goal.relabel j))) →
    Nonempty (Derivation body Γ goal)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def ConstructorNeutralSource : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (win : Program 3), CarrierShapeCases A c win →
    ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
      D A.presentation c Γ (carrierOn A c x) →
      D A.presentation c Γ (atom constructorHead x) →
      D A.presentation c Γ (atom neutralSource x)

def EarlierConstructorComputable : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms) (τ : Ty), τ ∈ K →
    ∀ (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
      D A.presentation c Γ (smallerOn A c P Q x) →
      D A.presentation c Γ (carrierOn A c y) →
      D A.presentation c Γ (atom P.head y) →
      D A.presentation c Γ (argumentsOn A P y) →
      D A.presentation c Γ (lexBelow Q y x) →
      D A.presentation c Γ (typedOn A τ y) →
      D A.presentation c Γ (computableOn A τ y)

/-- The direct reduct supply with a separate actual bottom branch. -/
def ConstructorReductCases (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (x y : OTerm α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (typedOn A τ x) →
    D A.presentation c Γ (atom P.head x) → D A.presentation c Γ (argumentsOn A P x) →
    D A.presentation c Γ (smallerOn A c P Q x) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c x y) →
    D A.presentation c Γ (atom bottomSource y ⊔ computableOn A τ y)

/-- The exact original constructor induction step. -/
def ConstructorStep (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms)
    (Q : ConstructorPrograms) : Prop :=
  ∀ (τ : Ty), τ ∈ K → ∀ (α : Type) (Γ : List (Formula α)) (x : OTerm α),
    D A.presentation c Γ (carrierOn A c x) → D A.presentation c Γ (typedOn A τ x) →
    D A.presentation c Γ (atom P.head x) → D A.presentation c Γ (argumentsOn A P x) →
    D A.presentation c Γ (smallerOn A c P Q x) →
    D A.presentation c Γ (computableOn A τ x)

def ConstructorStepFromReducts : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L₀ : Program 3) (U : Program 2) (c : Nat) (win : Program 3)
    (P : StackPrograms) (Q : ConstructorPrograms),
    JoinedAt A L₀ U c → CarrierShapeCases A c win → P.head = constructorHead →
    ConstructorReductCases A c P Q → ConstructorStep A c P Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1
