module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushTargetsV1

/-! Transfer the original bound row across a checked-instance refinement. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushAbstractTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushTargetsV1 (BoundPushRow)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms pushed instantiated)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def AdmittedPushFrameAdapter : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (old new : StackPrograms),
    new.push = old.push → new.bound = old.bound →
    (∀ (α : Type) (Γ : List (Formula α)) (e q r : OTerm α),
      D A.presentation c Γ (instantiated new e q r) →
      D A.presentation c Γ (instantiated old e q r)) →
    (∀ (σ : Ty) (α : Type) (Γ : List (Formula α)) (u e s b pred r : OTerm α),
      D A.presentation c Γ (pushed new (formulaType σ) u e s) →
      D A.presentation c Γ (instantiated new s b r) →
      D A.presentation c Γ (instantiated old e pred r) →
      D A.presentation c Γ (instantiated new e pred r)) →
    BoundPushRow A c old → BoundPushRow A c new

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushAbstractTargetsV1
