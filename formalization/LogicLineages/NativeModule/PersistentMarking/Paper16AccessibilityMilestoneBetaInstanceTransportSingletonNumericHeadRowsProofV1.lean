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

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericHeadRowsProofV1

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

private theorem choseOrdinary (xs : List.Vector Nat 4) (bound : Program 3) :
    routeValue xs 4 2 (matrixTermCases bound) = evaluate matrixOrdinary xs := rfl

private theorem choseNumbered (xs : List.Vector Nat 4) (bound : Program 3) :
    routeValue xs 5 5 (matrixTermCases bound) = evaluate matrixNumbered xs := rfl

set_option maxHeartbeats 300000 in
theorem ordinaryRow (bound : Program 3) (input depth head args : Nat) :
    matrixTermValue bound input depth (packNode 4 [head,args]) =
      packNode 4 [head,matrixArgsValue bound input depth args] := by
  let raw := packNode 4 [head,args]
  let xs := atParent bound input depth raw
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) (keyAtNode depth 4 [head,args])
  have child := argsChild bound matrixDepth (matrixField 1) input depth raw depth args keys.1
    (parentField bound input depth 4 1 [head,args] (by simp))
    (childEarlier depth 4 [head,args] args (by simp))
  have headCode : evaluate (matrixField 0) xs = head :=
    parentField bound input depth 4 0 [head,args] (by simp)
  have formed : evaluate matrixOrdinary xs = packNode 4 [head,matrixArgsValue bound input depth args] := by
    rw [matrixOrdinary,emitter]
    simp only [List.map_cons,List.map_nil]
    rw [headCode,child]
  exact (atNode bound input depth 4 [head,args]).trans ((choseOrdinary xs bound).trans formed)

set_option maxHeartbeats 300000 in
theorem numberedRow (bound : Program 3) (input depth head ty id left right : Nat) :
    matrixTermValue bound input depth (packNode 5 [head,ty,id,left,right]) =
      packNode 5 [head,ty,id,matrixArgsValue bound input depth left,matrixArgsValue bound input depth right] := by
  let fields := [head,ty,id,left,right]
  let raw := packNode 5 fields
  let xs := atParent bound input depth raw
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) (keyAtNode depth 5 fields)
  have l := argsChild bound matrixDepth (matrixField 3) input depth raw depth left keys.1
    (parentField bound input depth 5 3 fields (by simp [fields]))
    (childEarlier depth 5 fields left (by simp [fields]))
  have r := argsChild bound matrixDepth (matrixField 4) input depth raw depth right keys.1
    (parentField bound input depth 5 4 fields (by simp [fields]))
    (childEarlier depth 5 fields right (by simp [fields]))
  have headCode : evaluate (matrixField 0) xs = head :=
    parentField bound input depth 5 0 fields (by simp [fields])
  have typeCode : evaluate (matrixField 1) xs = ty :=
    parentField bound input depth 5 1 fields (by simp [fields])
  have labelCode : evaluate (matrixField 2) xs = id :=
    parentField bound input depth 5 2 fields (by simp [fields])
  have formed : evaluate matrixNumbered xs =
      packNode 5 [head,ty,id,matrixArgsValue bound input depth left,matrixArgsValue bound input depth right] := by
    rw [matrixNumbered,emitter]
    simp only [List.map_cons,List.map_nil]
    rw [headCode,typeCode,labelCode,l,r]
  exact (atNode bound input depth 5 fields).trans ((choseNumbered xs bound).trans formed)

#print axioms ordinaryRow
#print axioms numberedRow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericHeadRowsProofV1
