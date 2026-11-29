module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaMatrixReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Honest raw contextual replay on actual positive matrix columns.
Frozen targete445f7086c7ed54c5da9e4b6e2f08884336459957bd971c1dbf2109f6a608961. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaMatrixReplayProofV1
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
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1 (exact_MatrixProjectedLambda)
open Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardProofV1 (exact_OpenLambdaOwnForward)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleLambdaMatrixReplayTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLambdaMatrixOwnReplay : OpenLambdaMatrixOwnReplay := by
  intro M P other B α Γ arg depth binder a b left right childLeft childRight cert k first last wholeFirst wholeLast replay
  have knownLeft := exact_MatrixProjectedLambda M arg depth binder a childLeft first
  have knownRight := exact_MatrixProjectedLambda M arg depth binder b childRight last
  have leftEqual : D B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn (rawLambdaTerm binder childLeft) left) :=
    (valueUnique (singletonMatrixValue M) (suc (rawLambdaTerm binder childLeft)) (suc left)
      ![arg,depth,rawLambdaTerm binder a] knownLeft wholeFirst).map cancelSuc
  have rightEqual : D B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn (rawLambdaTerm binder childRight) right) :=
    (valueUnique (singletonMatrixValue M) (suc (rawLambdaTerm binder childRight)) (suc right)
      ![arg,depth,rawLambdaTerm binder b] knownRight wholeLast).map cancelSuc
  have parent := exact_OpenLambdaOwnForward P other B α Γ binder childLeft cert childRight k replay
  exact inputsTransport (ownRun P (fullLambdaFallback other)) (suc k)
    ![rawLambdaTerm binder childLeft,lambdaWitnessTerm cert,rawLambdaTerm binder childRight]
    ![left,lambdaWitnessTerm cert,right]
    (fun i => Fin.cases leftEqual (Fin.cases ⟨refl _⟩ (Fin.cases rightEqual (fun i => Fin.elim0 i))) i) parent

#print axioms exact_OpenLambdaMatrixOwnReplay
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaMatrixReplayProofV1
