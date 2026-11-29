module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAdmittedOpenRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyProofV4
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedAccessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAdmittedOpenRowsProofV1
open LogicLineages.OrdinalComparison.TerminationOrdering
open Paper16AccessibilityMilestoneCommonTupleAdmittedOpenRowsTargetsV1
open Paper16AccessibilityMilestoneSelectedAssemblyProofV4 (exact_AssembleRows)
open Paper16AccessibilityMilestoneRawDepthProofV3 (exact_RawStackDepthRows)
open Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1 (exact_AdmittedStackBoundary)
open Paper16AccessibilityMilestoneConstructorCoordinatesProofV1 (exact_ConstructorRankLabelRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_ConstructorBagTotalRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedAccessProofV1 (exact_ConstructorBagAccessRowsAt)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2 (exact_ConstructorBelowRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRankBound)
attribute [local irreducible] ID1Completion.InternalControlGraph.programGraph
  Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1.admittedFrameCore
  Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1.validatedPush

set_option maxHeartbeats 400000 in
theorem exact_AdmittedOpenRows : AdmittedOpenRows := by
  intro S K W A L0 U c Q bt seed bf ef P Co guard joined typing bound lam shape beta push rows
  have rank := exact_ConstructorRankLabelRows S K W A P Co rfl rfl rfl rfl c
  exact exact_AssembleRows S K W A L0 U c P Co (headRankBound S K) bt
    rfl (exact_RawStackDepthRows S K W A P rfl c)
    (exact_AdmittedStackBoundary S K W A c seed _ _)
    rank (exact_ConstructorBagTotalRows S K W A P Co c)
    (exact_ConstructorBagAccessRowsAt S K W A L0 _ U c P Co guard joined typing rfl rfl rfl)
    (exact_ConstructorBelowRows S K W A c P Co (headRankBound S K) bf ef rank rfl rfl rfl)
    bound lam shape beta push rows

#print axioms exact_AdmittedOpenRows
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAdmittedOpenRowsProofV1
