module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaLexicalGateNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericSupportProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (constantZero)
open InternalEqualityTestEvaluationProof (exactSubtractionEvaluation)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (pack packNode)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowInternalSparsePairChecks (exact_PairValue)
open NumberedWindowInternalSparsePathEnvelope (run field cursor applyUnary)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (headTailOfCell cellAt)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (scratchRow)
open NumberedWindowInternalSparseFieldParserTableEvaluationProof (lookupAt rowSucc)
open NumberedWindowInternalAuxExchangeMemoStepTargets (currentKey packedKey rawSource rawTarget)
open NumberedWindowInternalAuxExchangeMemoStepDataProof (unaryValue binaryValue)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo contextualPair)
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalConsOf)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (compositeTwo compositeThree)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1

theorem exact_MatrixNumericRow (bound : Program 3) (input depth raw : Nat) :
    matrixRowValue bound input depth raw =
      evaluate (scratchRow (constantZero 2) (singletonMatrixStage bound))
        (pair depth raw ::ᵥ input ::ᵥ 0 ::ᵥ nil) := by
  rw [matrixRowValue,selectedContextMemo,compositeThree,contextualPair,compositeTwo]
  change evaluate (scratchRow (constantZero 2) (singletonMatrixStage bound))
    (evaluate NumberedWindowInternalSparsePair.pair (depth ::ᵥ raw ::ᵥ nil) ::ᵥ input ::ᵥ 0 ::ᵥ nil) = _
  rw [exact_PairValue]

theorem exact_MatrixNumericKeys : MatrixNumericKeys := by
  intro bound input depth raw prior code tape
  have current : evaluate currentKey tape = prior+1 := by
    rw [currentKey,unaryValue]
    rfl
  have packed : evaluate packedKey tape = pair depth raw + 1 := by
    rw [packedKey,unaryValue,current,code]
    rfl
  have reports := headTailOfCell (cellAt depth raw)
  constructor
  · rw [matrixDepth,rawSource,unaryValue,packed]
    exact reports.1
  · rw [matrixRaw,rawTarget,unaryValue,packed]
    exact reports.2

theorem exact_MatrixNumericLookup : MatrixNumericLookup := by
  intro bound dp qp input prior depth raw tape depthRead rawRead earlier
  rw [matrixChildRow,binaryValue,matrixChildOffset,binaryValue,matrixChildKey,binaryValue,
    depthRead,rawRead,exact_PairValue]
  change evaluate InternalRawListRecursion.lookup
    (evaluate InternalEqualityTest.subtract (pair depth raw ::ᵥ prior ::ᵥ nil)
      ::ᵥ matrixTableValue bound input prior ::ᵥ nil) = _
  rw [exactSubtractionEvaluation,exact_MatrixNumericRow]
  exact lookupAt (constantZero 2) (singletonMatrixStage bound) (input ::ᵥ 0 ::ᵥ nil)
    prior (pair depth raw) earlier

theorem exact_MatrixNumericParts : MatrixNumericParts := by
  intro bound input depth raw prior code tape
  let node := evaluate (matrixRoute (matrixTermCases bound)) tape
  let args := evaluate matrixArgs tape
  have row : matrixRowValue bound input depth raw = pair node args + 1 := by
    rw [exact_MatrixNumericRow,code,rowSucc,singletonMatrixStage,evalConsOf]
    rfl
  have stored := headTailOfCell (cellAt node args)
  unfold matrixTermValue matrixArgsValue
  rw [row]
  exact stored

private theorem cursorWithTail (i n : Nat) :
    run (cursor (i+1)) n = run (cursor i) (run cellTail n) := by
  induction i with
  | zero => simp only [cursor,applyValue]
  | succ i ih =>
      change run (applyUnary cellTail (cursor (i+1))) n =
        run (applyUnary cellTail (cursor i)) (run cellTail n)
      simp only [applyValue,ih]

private theorem fieldPacked (i tag : Nat) (fields : List Nat) (live : i < fields.length) :
    run (field i) (packNode tag fields) = fields.getD i 0 := by
  induction i generalizing tag fields with
  | zero =>
      cases fields with
      | nil => simp at live
      | cons a rest =>
          unfold field
          rw [applyValue,cursor,packNode,(headTailOfCell (cellAt tag (pack (a::rest)))).2]
          exact (headTailOfCell (cellAt a (pack rest))).1
  | succ i ih =>
      cases fields with
      | nil => simp at live
      | cons a rest =>
          unfold field
          rw [applyValue,cursorWithTail,packNode,(headTailOfCell (cellAt tag (pack (a::rest)))).2]
          have tight : i < rest.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using live
          have next := ih a rest tight
          exact next

theorem exact_MatrixNumericField : MatrixNumericField := by
  intro raw tag i fields shaped live
  rw [codeOfNode shaped]
  exact fieldPacked i tag fields live

#print axioms exact_MatrixNumericRow
#print axioms exact_MatrixNumericKeys
#print axioms exact_MatrixNumericLookup
#print axioms exact_MatrixNumericParts
#print axioms exact_MatrixNumericField

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericSupportProofV1
