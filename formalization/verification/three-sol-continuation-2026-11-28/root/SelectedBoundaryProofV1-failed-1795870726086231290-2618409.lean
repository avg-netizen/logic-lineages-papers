module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedSuppliersTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1

/-! Frozen concrete supplier target SHA-256 5efdef655e576f1e78e894c1fe0bee530f0daf4236b7a9b5cdea2da92b53fbc4. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedBoundaryProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowArithmeticTyCode (encodeTy)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (DepthRows)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (StackBoundaryRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (RankLabelRows constructorHead headRankBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (BagTotalRows constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesAccessTargetsV1 (BagAccessRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (BelowRows)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp JoinedAt)
open Paper16AccessibilityMilestoneSelectedSuppliersTargetsV1
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1 (exact_FrameInstanceBoundary)

attribute [local irreducible] ID1Completion.InternalControlGraph.programGraph
  Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1.frameInstanceCore
  Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1.cursorSeed
  Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1.validatedPush

set_option maxHeartbeats 20000 in
theorem exact_SelectedBoundary : SelectedBoundary := by
  intro S K W A c slotGuard seed
  have stack := exact_FrameInstanceBoundary S K W A c seed constructorHead
    (constructorArgument A.scalar (selectedSlotLeast A slotGuard) (K.map encodeTy))
  exact {
    instFree := stack.instFree
    instBottom := stack.instBottom
    instEmpty := stack.instEmpty
    emptyBound := stack.emptyBound
  }

#print axioms exact_SelectedBoundary
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedBoundaryProofV1
