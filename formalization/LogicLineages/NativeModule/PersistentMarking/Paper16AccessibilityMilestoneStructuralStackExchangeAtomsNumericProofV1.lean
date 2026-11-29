module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserRawPairProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericSupportProof

/-! All original raw inputs, including malformed bag payloads and absent head pairs.
Frozen target SHA-256 `95eb800b9a7fda0b603e92038794d71a8871433c0c8c82fd228acd709589a244`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTestEvaluationProof (exactPredecessorEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowExchangeAtoms (HeadPairs allowed bag)
open NumberedWindowFieldAlgorithm (unpack)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorOne vectorTwo literalEvaluation)
open NumberedWindowInternalLiteralCountNumeric (numericPermutation)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_ActualEncodedOutput)
open NumberedWindowInternalSparseFieldParserRawPairProof (encodedPair)
open NumberedWindowInternalSparseFieldParserTargets (encodeResult)
open NumberedWindowInternalSparsePairEvaluationProof (pairValue)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeAtomsTargetsV2

private theorem memberValue (codes : List Nat) (key : Nat) :
    run (literalMember codes) key = (decide (key ∈ codes)).toNat := by
  have coded (xs : List Nat) : Encodable.encode xs = numbersNumber xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Encodable.encode_list_cons,Encodable.encode_nat,ih,numbersNumber,Nat.add_comm 1] <;> rfl
  unfold run literalMember
  rw [evaluate,vectorTwo]
  change evaluate NumberedWindowInternalSparseScratchMembership.scratchMember
    (evaluate (NumberedWindowInternalFreshProbeDispatchProgram.literal 1 (Encodable.encode codes))
      (key ::ᵥ nil) ::ᵥ key ::ᵥ nil) = _
  rw [literalEvaluation,exact_AllInputScratchMembership,coded,numbersRoundTrip]
  change (codes.any (fun x => x == key)).toNat = _
  have same : codes.any (fun x => x == key) = decide (key ∈ codes) := by
    by_cases yes : key ∈ codes
    · rw [decide_eq_true yes]
      exact List.any_eq_true.mpr ⟨key,yes,by simp⟩
    · rw [decide_eq_false yes]
      cases observed : codes.any (fun x => x == key)
      · rfl
      · obtain ⟨x,hx,e⟩ := List.any_eq_true.mp observed
        exact False.elim (yes ((beq_iff_eq.mp e) ▸ hx))
  rw [same]

theorem exact_LiteralExchangeHeadFit : LiteralExchangeHeadFit := by
  intro hp a b
  unfold literalHeadExchange
  rw [evaluate,vectorOne]
  change run (literalMember (hp.map fun p => NumberedWindowPairAlgorithm.pair p.1 p.2))
    (evaluate NumberedWindowInternalSparsePair.pair (a ::ᵥ b ::ᵥ nil)) = _
  rw [pairValue,memberValue]
  have same : NumberedWindowPairAlgorithm.pair a b ∈ hp.map
      (fun p => NumberedWindowPairAlgorithm.pair p.1 p.2) ↔ (a,b) ∈ hp := by
    constructor
    · intro h
      obtain ⟨⟨p,q⟩,mem,code⟩ := List.mem_map.mp h
      have dec := congrArg NumberedWindowPairAlgorithm.decode code
      rw [encodedPair,encodedPair] at dec
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj dec)
      exact mem
    · intro h
      exact List.mem_map.mpr ⟨(a,b),h,rfl⟩
  unfold allowed
  by_cases h : (a,b) ∈ hp
  · rw [decide_eq_true h,decide_eq_true (same.mpr h)]
  · rw [decide_eq_false h,decide_eq_false (fun key => h (same.mp key))]

private theorem parseValue (a b : Nat) (i : Fin 2) :
    evaluate (rawBagParser i) (a ::ᵥ b ::ᵥ nil) =
      encodeResult (unpack ((a ::ᵥ b ::ᵥ nil).get i)) := by
  unfold rawBagParser
  rw [evaluate,vectorOne]
  exact exact_ActualEncodedOutput _

private theorem payloadValue (a b : Nat) (i : Fin 2) :
    evaluate (rawBagPayload i) (a ::ᵥ b ::ᵥ nil) =
      (encodeResult (unpack ((a ::ᵥ b ::ᵥ nil).get i))).pred := by
  unfold rawBagPayload
  rw [evaluate,vectorOne,exactPredecessorEvaluation,parseValue]

theorem exact_LiteralExchangeBagFit : LiteralExchangeBagFit := by
  intro a b
  let xs := a ::ᵥ b ::ᵥ nil
  have aValue : evaluate (rawBagParser 0) xs = encodeResult (unpack a) := parseValue a b 0
  have bValue : evaluate (rawBagParser 1) xs = encodeResult (unpack b) := parseValue a b 1
  rw [rawExchangeBag,evalBranch,aValue]
  cases left : unpack a with
  | none =>
    simp [encodeResult,bag,left] <;> rfl
  | some as =>
    rw [encodeResult,if_neg (Nat.succ_ne_zero _),evalBranch,bValue]
    cases right : unpack b with
    | none =>
      simp [encodeResult,bag,left,right] <;> rfl
    | some bs =>
      rw [encodeResult,if_neg (Nat.succ_ne_zero _)]
      have aPayload : evaluate (rawBagPayload 0) xs = numbersNumber as := by
        have val : evaluate (rawBagPayload 0) xs = (encodeResult (unpack a)).pred := payloadValue a b 0
        simpa only [left,encodeResult,Nat.pred_succ] using val
      have bPayload : evaluate (rawBagPayload 1) xs = numbersNumber bs := by
        have val : evaluate (rawBagPayload 1) xs = (encodeResult (unpack b)).pred := payloadValue a b 1
        simpa only [right,encodeResult,Nat.pred_succ] using val
      rw [evaluate]
      change evaluate NumberedWindowInternalLiteralCount.permutation
        (List.Vector.ofFn ![evaluate (rawBagPayload 0) xs,evaluate (rawBagPayload 1) xs]) = _
      rw [aPayload,bPayload,numericPermutation]
      simp [bag,left,right]

#print axioms exact_LiteralExchangeHeadFit
#print axioms exact_LiteralExchangeBagFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeAtomsNumericProofV1
