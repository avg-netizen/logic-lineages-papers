module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaOperandAlignmentProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets

/-! The actual application and direct reduction already present at the
lambda substitution consumer identify the weak aligned row's target coordinates. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaTargetCoordinatesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralBetaOperandAlignmentProof (AlignedBetaRow)
open NumberedWindowInternalNeutralFactsTargets (D direct)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)

def OpenApplicationDirectTargetCoordinates : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (α : Type) (Γ : List (Formula α))
    (x u t y ctx result dom cod fn arg sc st after : OTerm α),
    D A.presentation c Γ (accepts (windowApp A) x u t) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c t y) →
    D A.presentation c Γ (parsedApplicationInputs x u ctx result dom cod fn arg) →
    D A.presentation c Γ (addressReport y sc st after) →
    D A.presentation c Γ (eqn sc ctx ⊓ eqn st cod)

def OpenConsumingBetaTargetCoordinates : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (L₀ : Program 3) (U : Program 2) (α : Type) (Γ : List (Formula α))
    (x u t y ctx result dom cod fn arg sc st after q r d e f a bind body : OTerm α),
    D A.presentation c Γ (accepts (windowApp A) x u t) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c t y) →
    D A.presentation c Γ (parsedApplicationInputs x u ctx result dom cod fn arg) →
    AlignedBetaRow L₀ A.least U (sourceBody A.presentation c) Γ
      ctx dom cod fn arg sc st after q r d e f a bind body y →
    D A.presentation c Γ (eqn sc ctx ⊓ eqn st cod)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaTargetCoordinatesTargetsV1
