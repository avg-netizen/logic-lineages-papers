module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushProgramsProofV1

/-! The admitted environment preserves the full pushed-bound row.
Frozen target SHA-256 `edabdad92b8d25c037656b263c8644341dc204c89132ee90a2e553bb2f8e43f7`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedStack admittedFrameCore)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackInstance)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1 (validatedStack validatedPush)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushProgramsProofV1 (exact_AdmittedPushPrograms)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushTargetsV1

attribute [local irreducible] stackInstance frameInstanceCore cursorSeed admittedFrameCore validatedPush

private theorem admittedPushProjection (scalar cv : Program 1) (least : Program 3) (seed : Program 2)
    (head : Program 1) (argument : Program 2) :
    (admittedStack scalar cv least seed head argument).push = validatedPush scalar cv :=
  rfl

private theorem oldPushProjection (scalar cv : Program 1) (least : Program 3) (seed : Program 2)
    (head : Program 1) (argument : Program 2) :
    (validatedStack scalar cv least seed head argument).push = validatedPush scalar cv :=
  rfl

private theorem boundProjection (scalar cv : Program 1) (least : Program 3) (seed : Program 2)
    (head : Program 1) (argument : Program 2) :
    (admittedStack scalar cv least seed head argument).bound =
      (validatedStack scalar cv least seed head argument).bound :=
  rfl

private theorem oldInstanceProjection (scalar cv : Program 1) (least : Program 3) (seed : Program 2)
    (head : Program 1) (argument : Program 2) :
    (validatedStack scalar cv least seed head argument).inst =
      stackInstance scalar (frameInstanceCore least (cursorSeed seed)) :=
  rfl

private theorem admittedInstanceProjection (scalar cv : Program 1) (least : Program 3) (seed : Program 2)
    (head : Program 1) (argument : Program 2) :
    (admittedStack scalar cv least seed head argument).inst =
      stackInstance scalar (admittedFrameCore scalar least seed) :=
  rfl

set_option maxHeartbeats 50000 in
theorem exact_AdmittedPushBoundTransfer : AdmittedPushBoundTransfer := by
  intro S K W A c seed head argument inherited
  let old := validatedStack A.scalar A.contextGuard A.least seed head argument
  let new := admittedStack A.scalar A.contextGuard A.least seed head argument
  let scalar := A.scalar
  let cv := A.contextGuard
  let least := A.least
  let pushEq := admittedPushProjection scalar cv least seed head argument
  let oldPushEq := oldPushProjection scalar cv least seed head argument
  let boundEq := boundProjection scalar cv least seed head argument
  let instEq := oldInstanceProjection scalar cv least seed head argument
  let admitEq := admittedInstanceProjection scalar cv least seed head argument
  exact exact_AdmittedPushPrograms S K W A c old new scalar cv least seed
    (pushEq.trans oldPushEq.symm) boundEq pushEq instEq admitEq inherited

#print axioms exact_AdmittedPushBoundTransfer

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushProofV1
