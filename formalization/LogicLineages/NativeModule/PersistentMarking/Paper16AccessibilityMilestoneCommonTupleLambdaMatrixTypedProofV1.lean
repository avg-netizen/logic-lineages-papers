module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaMatrixTypedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaMatrixReplayProofV1
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaMatrixTypedProofV1
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraph (programGraph)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof (z)
open NumberedWindowInternalLiteralLambdaChildRawRebuildProof (exact_OpenRebuildLambdaChildRaw)
open Paper16AccessibilityMilestoneCommonTupleLambdaMatrixReplayProofV1 (exact_OpenLambdaMatrixOwnReplay)
open Paper16AccessibilityMilestoneCommonTupleLambdaMatrixTypedTargetsV1
attribute [local irreducible] programGraph

theorem exact_OpenLambdaMatrixTypedRaw : OpenLambdaMatrixTypedRaw := by
  intro s base T V TV baseM leaf other M Q P B α Γ ctx ty arg depth binder a b left right
    childLeft childRight cert first last wholeFirst wholeLast leftQ rightQ child
  have replayed := exact_OpenLambdaMatrixOwnReplay M P other B α Γ arg depth binder a b left right
    childLeft childRight cert z first last wholeFirst wholeLast child
  exact exact_OpenRebuildLambdaChildRaw s base T V TV baseM leaf other ctx ty left _ right leftQ rightQ replayed

#print axioms exact_OpenLambdaMatrixTypedRaw
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaMatrixTypedProofV1
