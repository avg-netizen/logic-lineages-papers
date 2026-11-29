module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixTypedTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixReplayProofV1
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixTypedProofV1
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraph (programGraph)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof (z)
open NumberedWindowInternalLiteralLambdaChildRawRebuildProof (exact_OpenRebuildLambdaChildRaw)
open Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixReplayProofV1 (exact_OpenAuxiliaryMatrixOwnReplay)
open Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixTypedTargetsV1
attribute [local irreducible] programGraph

theorem exact_OpenAuxiliaryMatrixTypedRaw : OpenAuxiliaryMatrixTypedRaw := by
  intro s base T V TV baseM leaf other M Q P B α Γ ctx ty arg depth dom cod a b operand left right
    childLeft childRight argImage cert first last operandReport wholeFirst wholeLast leftQ rightQ child
  have replayed := exact_OpenAuxiliaryMatrixOwnReplay M P other B α Γ arg depth dom cod a b operand left right
    childLeft childRight argImage cert z first last operandReport wholeFirst wholeLast child
  exact exact_OpenRebuildLambdaChildRaw s base T V TV baseM leaf other ctx ty left _ right leftQ rightQ replayed

#print axioms exact_OpenAuxiliaryMatrixTypedRaw
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixTypedProofV1
