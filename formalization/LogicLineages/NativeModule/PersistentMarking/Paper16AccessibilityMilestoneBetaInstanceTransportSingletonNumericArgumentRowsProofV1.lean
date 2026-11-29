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

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericArgumentRowsProofV1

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

theorem emptyArgs (bound : Program 3) (input depth : Nat) :
    matrixArgsValue bound input depth 0 = 0 := by
  by_cases emptyKey : pair depth 0 = 0
  · rw [matrixArgsValue,exact_MatrixNumericRow,emptyKey,rowZero]
    rfl
  · have key := succKey depth 0 (Nat.pos_of_ne_zero emptyKey)
    have keys := exact_MatrixNumericKeys bound input depth 0 (prevKey depth 0) key
    rw [(exact_MatrixNumericParts bound input depth 0 (prevKey depth 0) key).2,
      matrixArgs,evalBranch,unaryValue,keys.2]
    rfl

theorem packedArgs (bound : Program 3) (input depth head tail : Nat) :
    matrixArgsValue bound input depth (pair head tail + 1) =
      pair (matrixTermValue bound input depth head) (matrixArgsValue bound input depth tail) + 1 := by
  let raw := pair head tail + 1
  let prev := prevKey depth raw
  let xs := atParent bound input depth raw
  have key := succKey depth raw (keyPositive depth raw (by exact Nat.zero_lt_succ _))
  have keys := exact_MatrixNumericKeys bound input depth raw prev key
  have shape := cellAt head tail
  have reads := headTailOfCell shape
  have first : evaluate (unaryAfter cellHead matrixRaw) xs = head := by
    rw [unaryValue,keys.2]
    exact reads.1
  have second : evaluate (unaryAfter cellTail matrixRaw) xs = tail := by
    rw [unaryValue,keys.2]
    exact reads.2
  have before₁ : pair depth head ≤ prev := by
    have smaller := exact_SingletonMatrixRank.1 depth head raw (Nat.lt_succ_of_le (pairBounds head tail).1)
    dsimp only [prev,prevKey]
    omega
  have before₂ : pair depth tail ≤ prev := by
    have smaller := exact_SingletonMatrixRank.1 depth tail raw (Nat.lt_succ_of_le (pairBounds head tail).2)
    dsimp only [prev,prevKey]
    omega
  have left := termChild bound matrixDepth (unaryAfter cellHead matrixRaw) input depth raw depth head
    keys.1 first before₁
  have right := argsChild bound matrixDepth (unaryAfter cellTail matrixRaw) input depth raw depth tail
    keys.1 second before₂
  rw [(exact_MatrixNumericParts bound input depth raw prev key).2,matrixArgs,evalBranch,unaryValue,
    keys.2,flagOfCell shape]
  simp only [Nat.one_ne_zero,if_false,evalConsOf]
  have leftHere : evaluate (matrixChildTerm matrixDepth (unaryAfter cellHead matrixRaw))
      (matrixTapeValue bound input prev) = matrixTermValue bound input depth head := left
  have rightHere : evaluate (matrixChildArgs matrixDepth (unaryAfter cellTail matrixRaw))
      (matrixTapeValue bound input prev) = matrixArgsValue bound input depth tail := right
  rw [leftHere,rightHere]

#print axioms emptyArgs
#print axioms packedArgs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericArgumentRowsProofV1
