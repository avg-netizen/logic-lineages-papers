module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticCodecLaws
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaLexicalGateNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericChildRowsProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericLambdaRowProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (constantZero)
open InternalAcceptanceCalibrationProof (actualConjunctionEvaluation evalBranch)
open InternalEqualityTestEvaluationProof
  (exactPredecessorEvaluation vectorThree)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (pack unpackNode packNode)
open NumberedWindowAtomicRawStepFieldProof (nodePacked)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticNodeProof (nodeBelow)
open NumberedWindowArithmeticCodecLaws (pairBounds)
open NumberedWindowInternalSparsePathEnvelope (nodeGood run field)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt flagOfCell headTailOfCell)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParserTableEvaluationProof (rowZero)
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalConsOf)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter)
open NumberedWindowInternalAuxExchangeMemoStepDataProof (unaryValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericSupportProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankProofV1 (exact_SingletonMatrixRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsTargetsV1

open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericRouteProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericChildRowsProofV1

private theorem choseLambda (xs : List.Vector Nat 4) (bound : Program 3) :
    routeValue xs 2 2 (matrixTermCases bound) = evaluate matrixLambda xs := rfl

set_option maxHeartbeats 300000 in
theorem lambdaRow (bound : Program 3) (input depth ty body : Nat) :
    matrixTermValue bound input depth (packNode 2 [ty,body]) =
      packNode 2 [ty,matrixTermValue bound input (depth+1) body] := by
  let raw := packNode 2 [ty,body]
  let xs := atParent bound input depth raw
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) (keyAtNode depth 2 [ty,body])
  have bump : evaluate (unaryAfter .succ matrixDepth) xs = depth+1 := by
    rw [unaryValue,keys.1]
    rfl
  have earlier : pair (depth+1) body ≤ prevKey depth raw := by
    have smaller := exact_SingletonMatrixRank.2 depth ty body
    dsimp only [prevKey,raw]
    omega
  have child := termChild bound (unaryAfter .succ matrixDepth) (matrixField 1)
    input depth raw (depth+1) body bump (parentField bound input depth 2 1 [ty,body] (by simp)) earlier
  have binder : evaluate (matrixField 0) xs = ty :=
    parentField bound input depth 2 0 [ty,body] (by simp)
  have formed : evaluate matrixLambda xs = packNode 2 [ty,matrixTermValue bound input (depth+1) body] := by
    rw [matrixLambda,emitter]
    simp only [List.map_cons,List.map_nil]
    rw [binder,child]
  exact (atNode bound input depth 2 [ty,body]).trans ((choseLambda xs bound).trans formed)

#print axioms lambdaRow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericLambdaRowProofV1
