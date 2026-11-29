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

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericRouteProofV1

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

def prevKey (depth raw : Nat) := pair depth raw - 1

abbrev atParent (bound : Program 3) (input depth raw : Nat) :=
  matrixTapeValue bound input (prevKey depth raw)

theorem keyPositive (depth raw : Nat) (positive : 0 < raw) :
    0 < pair depth raw :=
  Nat.lt_of_lt_of_le positive (pairBounds depth raw).2

theorem succKey (depth raw : Nat) (positive : 0 < pair depth raw) :
    pair depth raw = prevKey depth raw + 1 := by
  unfold prevKey
  omega

private theorem nodePositive (tag : Nat) (fields : List Nat) : 0 < packNode tag fields := by
  unfold packNode
  omega

theorem keyAtNode (depth tag : Nat) (fields : List Nat) :
    pair depth (packNode tag fields) = prevKey depth (packNode tag fields) + 1 :=
  succKey depth (packNode tag fields) (keyPositive depth _ (nodePositive tag fields))

private theorem itReads (bound : Program 3) (input depth raw : Nat)
    (key : pair depth raw = prevKey depth raw + 1) (tag i : Nat) (fields : List Nat)
    (report : unpackNode raw = some (tag,fields)) (index : i < fields.length) :
    evaluate (matrixField i) (atParent bound input depth raw) = fields.getD i 0 := by
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) key
  rw [matrixField,unaryValue,keys.2]
  exact exact_MatrixNumericField raw tag i fields report index

theorem parentField (bound : Program 3) (input depth tag i : Nat) (fields : List Nat)
    (index : i < fields.length) :
    evaluate (matrixField i) (atParent bound input depth (packNode tag fields)) = fields.getD i 0 :=
  itReads bound input depth (packNode tag fields) (keyAtNode depth tag fields) tag i fields
    (nodePacked tag fields) index

private theorem nodeBit (tag arity raw : Nat) :
    run (nodeGood (literal 1 tag) arity) raw = 0 ∨
      run (nodeGood (literal 1 tag) arity) raw = 1 := by
  unfold run nodeGood
  rw [actualConjunctionEvaluation]
  split <;> simp

private theorem stageProbe (bound : Program 3) (input depth raw tag : Nat) (fields : List Nat)
    (key : pair depth raw = prevKey depth raw + 1) (read : unpackNode raw = some (tag,fields))
    (tag₀ arity : Nat) :
    evaluate (matrixTermProbe tag₀ arity) (atParent bound input depth raw) =
      if tag = tag₀ ∧ fields.length = arity then 1 else 0 := by
  have keys := exact_MatrixNumericKeys bound input depth raw (prevKey depth raw) key
  rw [matrixTermProbe,unaryValue,keys.2]
  have check := nodeArity (literal 1 tag₀) arity raw tag₀ (literalEvaluation 1 tag₀ (raw ::ᵥ nil))
  by_cases selected : tag = tag₀ ∧ fields.length = arity
  · rw [if_pos selected]
    exact check.mpr ⟨fields,by simpa only [selected.1] using read,selected.2⟩
  · rw [if_neg selected]
    rcases nodeBit tag₀ arity raw with no | yes
    · exact no
    · obtain ⟨values,same,len⟩ := check.mp yes
      obtain ⟨left,right⟩ := Prod.mk.inj (Option.some.inj (read.symm.trans same))
      exact False.elim (selected ⟨left,by simpa only [← right] using len⟩)

def routeValue (tape : List.Vector Nat 4) (tag arity : Nat) :
    List (Nat × Nat × Program 4) → Nat
  | [] => 0
  | (key,size,run)::rest => if tag = key ∧ arity = size then evaluate run tape else routeValue tape tag arity rest

private theorem atRoute (bound : Program 3) (input depth raw tag : Nat) (fields : List Nat)
    (key : pair depth raw = prevKey depth raw + 1) (read : unpackNode raw = some (tag,fields))
    (rows : List (Nat × Nat × Program 4)) :
    evaluate (matrixRoute rows) (atParent bound input depth raw) =
      routeValue (atParent bound input depth raw) tag fields.length rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
      obtain ⟨tag₀,n,P⟩ := row
      rw [matrixRoute,evalBranch,stageProbe bound input depth raw tag fields key read,routeValue]
      by_cases selected : tag = tag₀ ∧ fields.length = n
      · simp [selected]
      · simp [selected,ih]

theorem atNode (bound : Program 3) (input depth tag : Nat) (fields : List Nat) :
    matrixTermValue bound input depth (packNode tag fields) =
      routeValue (atParent bound input depth (packNode tag fields))
        tag fields.length (matrixTermCases bound) := by
  let raw := packNode tag fields
  have key := keyAtNode depth tag fields
  exact ((exact_MatrixNumericParts bound input depth raw (prevKey depth raw) key).1).trans
    (atRoute bound input depth raw tag fields key (nodePacked tag fields) (matrixTermCases bound))

#print axioms atNode
#print axioms parentField

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericRouteProofV1
