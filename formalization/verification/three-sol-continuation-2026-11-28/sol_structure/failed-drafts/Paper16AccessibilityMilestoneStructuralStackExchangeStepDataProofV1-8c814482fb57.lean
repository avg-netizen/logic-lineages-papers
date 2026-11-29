module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserRawPairProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1

/-! Read an actual earlier exchange row on a strictly smaller original pair.
Frozen target SHA-256 `74f8086a7910984214796f95342b45a500c72cf0f0a7f911f56b7ef42d0cb58c`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeStepDataProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (conjunction)
open InternalAcceptanceCalibrationProof (actualConjunctionEvaluation evalBranch)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorTwo exactEqualityEvaluation exactSubtractionEvaluation)
open InternalRawListRecursion (lookup)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowExchangeAlgorithm (table row next)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowFieldAlgorithm (unpack unpackNode)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter binaryAfter)
open NumberedWindowInternalAuxExchangeMemoStepDataProof (args unaryValue binaryValue)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparseFieldCell (chosenCell cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_ActualEncodedOutput)
open NumberedWindowInternalSparseFieldParserRawPairProof (encodedPair)
open NumberedWindowInternalSparseFieldParserTargets (encodeResult)
open NumberedWindowInternalSparsePairEvaluationProof (pairValue)
open NumberedWindowInternalSparsePathEnvelope (field run)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
  (cellAt flagOfCell noFlagOfNone headTailOfCell noNode nodeOfCell)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (priorRawRow)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2

theorem exchangeAndValue {n : Nat} (p q : Program n) (xs : List.Vector Nat n) (a b : Bool)
    (v : evaluate p xs = a.toNat) (w : evaluate q xs = b.toNat) :
    evaluate (conjunction p q) xs = (a && b).toNat := by
  rw [actualConjunctionEvaluation,v,w]
  cases a <;> cases b <;> rfl

theorem exchangeEitherValue (p q : Program 4) (xs : List.Vector Nat 4) (a b : Bool)
    (v : evaluate p xs = a.toNat) (w : evaluate q xs = b.toNat) :
    evaluate (exchangeEither p q) xs = (a || b).toNat := by
  rw [exchangeEither,evalBranch,v,w]
  cases a <;> cases b <;> rfl

theorem exchangeEqualityValue (p q : Program 4) (xs : List.Vector Nat 4) (a b : Nat)
    (v : evaluate p xs = a) (w : evaluate q xs = b) :
    evaluate (binaryAfter equalityTest p q) xs = (a == b).toNat := by
  rw [binaryValue,v,w,exactEqualityEvaluation]
  by_cases h : a = b
  · subst b
    rw [if_pos rfl,beq_self_eq_true]
    rfl
  · have off : (a == b) = false := by
      cases actual : (a == b)
      · rfl
      · exact False.elim (h (beq_iff_eq.mp actual))
    rw [if_neg h,off]
    rfl

theorem exchangeTagValue (n : Nat) (p : Program 4) (xs : List.Vector Nat 4) :
    evaluate (tagAt n p) xs = ((unpackNode (evaluate p xs)).any (fun a => a.1 == n)).toNat := by
  let k := evaluate p xs
  cases found : chosenCell k with
  | none =>
    have miss := noFlagOfNone found
    have unknown := noNode found
    rw [tagAt,actualConjunctionEvaluation,unaryValue]
    change (if run cellGood k = 1 ∧ _ then 1 else 0) = _
    rw [show unpackNode (evaluate p xs) = none from unknown]
    simp [miss] <;> rfl
  | some code =>
    obtain ⟨tag,body⟩ := code
    have flag := flagOfCell found
    obtain ⟨h,t⟩ := headTailOfCell found
    have choice := nodeOfCell found
    rw [tagAt,actualConjunctionEvaluation,unaryValue]
    change (if run cellGood k = 1 ∧ _ then 1 else 0) = _
    rw [flag,show unpackNode (evaluate p xs) = _ from choice]
    simp only [true_and]
    rw [actualConjunctionEvaluation]
    have eq := exchangeEqualityValue (unaryAfter cellHead p)
      (NumberedWindowInternalFreshProbeDispatchProgram.literal 4 n) xs tag n
      (by rw [unaryValue]; exact h) (literalEvaluation 4 n xs)
    rw [eq,evalBranch,unaryValue,unaryValue]
    change (if (if (tag == n).toNat = 1 ∧
        (if run NumberedWindowInternalSparseFieldParser.parser (run cellTail k) = 0 then
          evaluate (InternalAcceptance.constantZero 4) xs else evaluate (InternalLessThan.constantOne 4) xs)
          = 1 then 1 else 0) = 1 then 1 else 0) = _
    rw [t]
    unfold run
    rw [exact_ActualEncodedOutput]
    have zero : evaluate (InternalAcceptance.constantZero 4) xs = 0 := rfl
    have one : evaluate (InternalLessThan.constantOne 4) xs = 1 := rfl
    cases decoded : unpack body
    · simp [encodeResult,zero] <;> rfl
    · cases equal : (tag == n)
      all_goals simp [encodeResult,equal,one] <;> rfl

theorem exchangeFieldValue (p : Program 4) (xs : List.Vector Nat 4)
    (a tag : Nat) (fs : List Nat) (i : Nat)
    (v : evaluate p xs = a) (h : unpackNode a = some (tag,fs)) :
    evaluate (unaryAfter (field i) p) xs = fs.getD i 0 := by
  rw [unaryValue,v,codeOfNode h,fieldPacked]
  clear h
  induction i generalizing fs with
  | zero => cases fs <;> rfl
  | succ i ih => cases fs with
    | nil => rfl
    | cons x ts => exact ih ts

private theorem lengthTable (hp : HeadPairs) (n : Nat) : (table hp n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [table,ih]

private theorem indexTable (hp : HeadPairs) {j n : Nat} (smaller : j < n) :
    (table hp n)[j]? = some (next hp (table hp j) j) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases before : j < n
    · simp only [table,List.getElem?_append_left (lengthTable hp n ▸ before)]
      exact ih before
    · obtain rfl : j = n := by omega
      simpa only [table,lengthTable] using
        (List.getElem?_concat_length (l := table hp j) (a := next hp (table hp j) j))

theorem exchangeCodePair (hp : HeadPairs) (a b : Nat) :
    exchangeCode hp (pair a b) = pair (row hp a b).1.toNat (row hp a b).2.toNat + 1 := by
  rw [exchangeCode,encodedPair]
  rfl

theorem exchangeRelatedValue (hp : HeadPairs) (i old : Nat) (p q : Program 4) (a b : Nat)
    (left : evaluate p (args i old) = a) (right : evaluate q (args i old) = b)
    (below : pair a b < i+1)
    (previous : ∀ child, child < i+1 →
      evaluate lookup ((i-child) ::ᵥ old ::ᵥ nil) = exchangeCode hp child) (terms : Bool) :
    let bit := (table hp (i+1)).getD (pair a b) (false,false)
    evaluate (unaryAfter (if terms then cellHead else cellTail) (relatedRow p q)) (args i old) =
      (if terms then bit.1 else bit.2).toNat := by
  intro bit
  have key : evaluate (binaryAfter NumberedWindowInternalSparsePair.pair p q) (args i old) = pair a b := by
    rw [binaryValue,left,right,pairValue]
  have sel : evaluate (relatedRow p q) (args i old) =
      evaluate lookup ((i-pair a b) ::ᵥ old ::ᵥ nil) := by
    rw [relatedRow,priorRawRow,evaluate,vectorTwo]
    change evaluate lookup
      (evaluate (binaryAfter InternalEqualityTest.subtract
        (binaryAfter NumberedWindowInternalSparsePair.pair p q) (.projection 0)) (args i old)
        ::ᵥ old ::ᵥ nil) = _
    rw [binaryValue,key]
    exact congrArg (fun n => evaluate lookup (n ::ᵥ old ::ᵥ nil))
      (exactSubtractionEvaluation (pair a b) i)
  have priorBit : bit = row hp a b := by
    change (table hp (i+1)).getD (pair a b) (false,false) = row hp a b
    rw [List.getD_eq_getElem?_getD,indexTable hp below]
    rfl
  rw [unaryValue,sel,previous _ below,exchangeCodePair,priorBit]
  have actual := headTailOfCell (cellAt (row hp a b).1.toNat (row hp a b).2.toNat)
  cases terms
  · exact actual.2
  · exact actual.1

#print axioms exchangeTagValue
#print axioms exchangeFieldValue
#print axioms exchangeCodePair
#print axioms exchangeRelatedValue

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeStepDataProofV1
