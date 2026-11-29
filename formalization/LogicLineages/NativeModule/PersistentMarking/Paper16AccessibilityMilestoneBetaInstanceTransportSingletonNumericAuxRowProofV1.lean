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

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericAuxRowProofV1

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

private theorem choseAuxiliary (xs : List.Vector Nat 4) (bound : Program 3) :
    routeValue xs 6 4 (matrixTermCases bound) = evaluate matrixAuxiliary xs := rfl

set_option maxHeartbeats 300000 in
theorem auxiliaryRow (bound : Program 3) (input depth dom cod fn arg : Nat) :
    matrixTermValue bound input depth (packNode 6 [dom,cod,fn,arg]) =
      packNode 6 [dom,cod,matrixTermValue bound input depth fn,matrixTermValue bound input depth arg] := by
  let fields := [dom,cod,fn,arg]
  let raw := packNode 6 fields
  let xs := atParent bound input depth raw
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) (keyAtNode depth 6 fields)
  have f := termChild bound matrixDepth (matrixField 2) input depth raw depth fn keys.1
    (parentField bound input depth 6 2 fields (by simp [fields]))
    (childEarlier depth 6 fields fn (by simp [fields]))
  have a := termChild bound matrixDepth (matrixField 3) input depth raw depth arg keys.1
    (parentField bound input depth 6 3 fields (by simp [fields]))
    (childEarlier depth 6 fields arg (by simp [fields]))
  have domain : evaluate (matrixField 0) xs = dom :=
    parentField bound input depth 6 0 fields (by simp [fields])
  have codomain : evaluate (matrixField 1) xs = cod :=
    parentField bound input depth 6 1 fields (by simp [fields])
  have formed : evaluate matrixAuxiliary xs =
      packNode 6 [dom,cod,matrixTermValue bound input depth fn,matrixTermValue bound input depth arg] := by
    rw [matrixAuxiliary,emitter]
    simp only [List.map_cons,List.map_nil]
    rw [domain,codomain,f,a]
  exact (atNode bound input depth 6 fields).trans ((choseAuxiliary xs bound).trans formed)

#print axioms auxiliaryRow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericAuxRowProofV1
