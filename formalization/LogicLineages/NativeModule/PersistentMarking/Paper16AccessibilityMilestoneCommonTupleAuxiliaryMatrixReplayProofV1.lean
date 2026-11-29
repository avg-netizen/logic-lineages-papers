module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Honest raw contextual replay on actual positive matrix columns.
Frozen target3db54d116992f939dca2edf3ca7bc58e0868018d375512ae5810de55270ae823. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixReplayProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open ID1Completion.InternalTagArithmeticSupportProof (refl cancelSuc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationProofV1 (exact_MatrixProjectedApplication)
open NumberedWindowInternalSparseRawRunLiftOwnProof (liftedOwnRun)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm functionWitnessTerm)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixReplayTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenAuxiliaryMatrixOwnReplay : OpenAuxiliaryMatrixOwnReplay := by
  intro M P other B α Γ arg depth dom cod a b operand left right childLeft childRight argImage cert k first last operandReport wholeFirst wholeLast replay
  have knownLeft := exact_MatrixProjectedApplication M B α Γ arg depth dom cod a operand childLeft argImage first operandReport
  have knownRight := exact_MatrixProjectedApplication M B α Γ arg depth dom cod b operand childRight argImage last operandReport
  have leftEqual : D B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn (auxiliaryTerm dom cod childLeft argImage) left) :=
    (valueUnique (singletonMatrixValue M) (suc (auxiliaryTerm dom cod childLeft argImage)) (suc left)
      ![arg,depth,auxiliaryTerm dom cod a operand] knownLeft wholeFirst).map cancelSuc
  have rightEqual : D B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn (auxiliaryTerm dom cod childRight argImage) right) :=
    (valueUnique (singletonMatrixValue M) (suc (auxiliaryTerm dom cod childRight argImage)) (suc right)
      ![arg,depth,auxiliaryTerm dom cod b operand] knownRight wholeLast).map cancelSuc
  have parent := liftedOwnRun P (fullLambdaFallback other) dom cod argImage childLeft cert childRight k replay
  exact inputsTransport (ownRun P (fullLambdaFallback other)) (suc k)
    ![auxiliaryTerm dom cod childLeft argImage,functionWitnessTerm cert,auxiliaryTerm dom cod childRight argImage]
    ![left,functionWitnessTerm cert,right]
    (fun i => Fin.cases leftEqual (Fin.cases ⟨refl _⟩ (Fin.cases rightEqual (fun i => Fin.elim0 i))) i) parent

#print axioms exact_OpenAuxiliaryMatrixOwnReplay
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAuxiliaryMatrixReplayProofV1
