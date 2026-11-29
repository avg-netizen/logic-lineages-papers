module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushAbstractTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushCoreTargetsV1

/-! The same bound law through named physical program projections. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushProgramsTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushTargetsV1 (BoundPushRow)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1 (validatedPush)

def AdmittedPushPrograms : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (old new : StackPrograms)
    (scalar cv : Program 1) (least : Program 3) (seed : Program 2),
    new.push = old.push →
    new.bound = old.bound →
    new.push = validatedPush scalar cv →
    old.inst = stackInstance scalar (frameInstanceCore least (cursorSeed seed)) →
    new.inst = stackInstance scalar (admittedFrameCore scalar least seed) →
    BoundPushRow A c old → BoundPushRow A c new

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushProgramsTargetsV1
