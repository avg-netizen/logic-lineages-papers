module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTargetsV2

/-! Changing only the push program preserves the four original boundary laws.
The stack remains abstract here to avoid normalizing concrete graph programs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedBoundaryTransportTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (StackBoundaryRows)

def BoundaryUpdatePush : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (P : StackPrograms) (push : Program 4),
    StackBoundaryRows A c P → StackBoundaryRows A c { P with push := push }

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedBoundaryTransportTargetsV1
