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

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericRouteProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericChildRowsProofV1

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

theorem childEarlier (depth tag : Nat) (fields : List Nat) (child : Nat) (slot : child ∈ fields) :
    pair depth child ≤ prevKey depth (packNode tag fields) := by
  have rawBelow : child < packNode tag fields := by
    rw [← exact_ExactTaggedNodeCodec.1]
    exact nodeBelow tag fields child slot
  have prior := exact_SingletonMatrixRank.1 depth child (packNode tag fields) rawBelow
  unfold prevKey
  omega

theorem termChild (bound : Program 3) (d q : Program 4) (input depth raw childDepth childRaw : Nat)
    (depthRead : evaluate d (atParent bound input depth raw) = childDepth)
    (rawRead : evaluate q (atParent bound input depth raw) = childRaw)
    (before : pair childDepth childRaw ≤ prevKey depth raw) :
    evaluate (matrixChildTerm d q) (atParent bound input depth raw) =
      matrixTermValue bound input childDepth childRaw := by
  rw [matrixChildTerm,unaryValue,exact_MatrixNumericLookup bound d q input
    (prevKey depth raw) childDepth childRaw depthRead rawRead before]
  rfl

theorem argsChild (bound : Program 3) (d q : Program 4) (input depth raw childDepth childRaw : Nat)
    (depthRead : evaluate d (atParent bound input depth raw) = childDepth)
    (rawRead : evaluate q (atParent bound input depth raw) = childRaw)
    (before : pair childDepth childRaw ≤ prevKey depth raw) :
    evaluate (matrixChildArgs d q) (atParent bound input depth raw) =
      matrixArgsValue bound input childDepth childRaw := by
  rw [matrixChildArgs,unaryValue,exact_MatrixNumericLookup bound d q input
    (prevKey depth raw) childDepth childRaw depthRead rawRead before]
  rfl

theorem emitter (tag : Nat) (fields : List (Program 4)) (xs : List.Vector Nat 4) :
    evaluate (matrixNode tag fields) xs = packNode tag (fields.map (fun p => evaluate p xs)) := by
  have payload : ∀ ps : List (Program 4),
      evaluate (ps.foldr NumberedWindowInternalFreshProbeEmitter.consOf (constantZero 4)) xs =
        pack (ps.map (fun p => evaluate p xs)) := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.foldr_cons,List.map_cons,evalConsOf,ih,pack]
  rw [matrixNode,evalConsOf,literalEvaluation,payload,packNode]

#print axioms childEarlier
#print axioms termChild
#print axioms argsChild
#print axioms emitter

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericChildRowsProofV1
