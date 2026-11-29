module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericSupportProof

/-! Frozen target SHA-256 a0c22388b18ba171d71fb69e6463c5fc12716d98f297fdfa0f2c22d795673d12. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalLessThan (ltTest)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open InternalRawListRecursion (lookup)
open InternalRawListRecursionEvaluationProof (lookupConsZero lookupConsSuccessor)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowAddressAlgorithm (contextView)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode nodePacked)
open NumberedWindowFieldAlgorithm (unpack unpackNode packNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ParsedPayloadOnList)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open NumberedWindowMarkRootAlgorithm (guarded)
open NumberedWindowRootDispatchAlgorithm (fixed parts flagView)
open NumberedWindowSelectAlgorithm (select chosen fromOwner body)
open NumberedWindowSyntaxAlgorithm (syntaxBits termNext termParts)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyLabel)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1

private theorem unaryEval {n : Nat} (p : Program 1) (a : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a]) v = evaluate p (evaluate a v ::ᵥ nil) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem binaryEval {n : Nat} (p : Program 2) (a b : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) v = evaluate p (evaluate a v ::ᵥ evaluate b v ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem originalLookup (i : Nat) (xs : List Nat) (q : Nat) (inSlot : xs[i]? = some q) :
    evaluate lookup (i ::ᵥ numbersNumber xs ::ᵥ nil) = q := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at inSlot
    | cons a tail =>
      change some a = some q at inSlot
      cases inSlot
      exact lookupConsZero _ _
  | succ i ih =>
    cases xs with
    | nil => simp at inSlot
    | cons a tail =>
      change tail[i]? = some q at inSlot
      change evaluate lookup ((i+1) ::ᵥ (1 + Nat.pair a (numbersNumber tail)) ::ᵥ nil) = q
      rw [lookupConsSuccessor]
      exact ih tail inSlot

private theorem readFlag (flag : Nat) (extra : Bool) (h : flagView flag = some extra) :
    flag = if extra then 1 else 0 := by
  cases flag with
  | zero => simpa [flagView] using congrArg (fun x => if x then (1 : Nat) else 0) (Option.some.inj h)
  | succ k =>
    cases k with
    | zero => simpa [flagView] using congrArg (fun x => if x then (1 : Nat) else 0) (Option.some.inj h)
    | succ k => simp [flagView] at h

private theorem rawOwner (extra : Bool) (i : Nat) (domains : List Nat) (q r : Nat)
    (held : select extra i domains q r = true) :
    ∃ f ann k bs es picked xs, q = packNode 5 [f,ann,k+1,bs,es] ∧
      unpack (if extra then es else bs) = some xs ∧ xs[i]? = some picked := by
  unfold select guarded at held
  simp only [Bool.and_eq_true,and_assoc] at held
  obtain ⟨qTyped,_,moved⟩ := held
  cases view : unpackNode q with
  | none => simp [view] at moved
  | some a =>
    obtain ⟨tag,fields⟩ := a
    simp only [view,Option.any,body,fromOwner,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] at moved
    obtain ⟨rfl,active,picked⟩ := moved
    simp only [syntaxBits,termNext,view,Option.any] at qTyped
    rcases fields with _ | ⟨f,_ | ⟨ann,_ | ⟨label,_ | ⟨bs,_ | ⟨es,_ | ⟨excess,rest⟩⟩⟩⟩⟩⟩ <;>
      simp [termParts] at qTyped
    cases label with
    | zero => exact (active rfl).elim
    | succ k =>
      cases take : chosen extra i bs es with
      | none => simp [take] at picked
      | some a =>
        unfold chosen at take
        cases args : unpack (if extra then es else bs) with
        | none => simp [args] at take
        | some xs =>
          have ix : xs[i]? = some a := by simpa [args] using take
          exact ⟨f,ann,k,bs,es,a,xs,codeOfNode view,args,ix⟩

set_option maxHeartbeats 550000 in
theorem exact_RawSelectLookupCheckNumeric : RawSelectLookupCheckNumeric := by
  intro entries heads q payload r fields payloadView held
  rcases fields with _ | ⟨flag,_ | ⟨i,_ | ⟨ds,_ | ⟨excess,rest⟩⟩⟩⟩ <;> simp only [parts,Bool.false_eq_true] at held
  change ((flagView flag).any (fun e => (contextView ds).any (fun d => select e i d q r))) = true at held
  cases flagAt : flagView flag with
  | none => simp [flagAt] at held
  | some extra =>
    cases atDomains : contextView ds with
    | none => simp [flagAt,atDomains] at held
    | some domains =>
      have accepted : select extra i domains q r = true := by simpa [flagAt,atDomains] using held
      obtain ⟨f,ann,k,bs,es,picked,xs,packed,parsed,chosenAt⟩ := rawOwner extra i domains q r accepted
      let v := tape q payload r
      have src : v.get 0 = q := rfl
      have cert : v.get 1 = payload := rfl
      have qView (n : Nat) : evaluate (frameSlot n 0) v = ([f,ann,k+1,bs,es].drop n).headD 0 := by
        rw [frameSlot,atSlot,src,packed,fieldPacked]
      have pView (n : Nat) : evaluate (frameSlot n 1) v = ([flag,i,ds].drop n).headD 0 := by
        rw [frameSlot,atSlot,cert,codeOfNode payloadView,fieldPacked]
      have headOK : run (header 5 5) q = 1 := by
        rw [packed]
        exact (nodeArity (literal 1 5) 5 (packNode 5 [f,ann,k+1,bs,es]) 5
          (literalEvaluation 1 5 (packNode 5 [f,ann,k+1,bs,es] ::ᵥ nil))).2
            ⟨[f,ann,k+1,bs,es],nodePacked 5 _,rfl⟩
      have positive : evaluate physicalCopyLabel v = 1 := by
        rw [physicalCopyLabel,binaryEval,qView 2]
        change evaluate ltTest (0 ::ᵥ (k+1) ::ᵥ nil) = 1
        rw [exactLessThanEvaluation,if_pos (Nat.zero_lt_succ k)]
      have decoded : evaluate rawSelectDecoded v = numbersNumber xs := by
        rw [rawSelectDecoded,evalBranch,pView 0]
        change (if flag = 0 then evaluate (rawSelectDecodeSide 3) v else evaluate (rawSelectDecodeSide 4) v) = _
        rw [readFlag flag extra flagAt]
        cases extra with
        | false =>
          change evaluate (rawSelectDecodeSide 3) v = _
          rw [rawSelectDecodeSide,unaryEval,qView 3]
          exact exact_ParsedPayloadOnList bs xs parsed
        | true =>
          change evaluate (rawSelectDecodeSide 4) v = _
          rw [rawSelectDecodeSide,unaryEval,qView 4]
          exact exact_ParsedPayloadOnList es xs parsed
      have seed : evaluate rawSelectSeed v = picked := by
        rw [rawSelectSeed,binaryEval,pView 1,decoded]
        exact originalLookup i xs picked chosenAt
      have member : evaluate rawSelectMember v = 1 := by
        rw [rawSelectMember,binaryEval,decoded,seed,exact_AllInputScratchMembership,numbersRoundTrip]
        have rawMember : xs.any (fun a => a == picked) = true :=
          List.any_eq_true.mpr ⟨picked,List.mem_of_getElem? chosenAt,by simp⟩
        simp only [Option.any_some,rawMember] <;> rfl
      change evaluate rawSelectLookupCheck v = 1
      rw [rawSelectLookupCheck,conjunctionEvaluation,atSlot,src,headOK,conjunctionEvaluation,positive,member] <;> rfl

#print axioms exact_RawSelectLookupCheckNumeric

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectLookupNumericProofV1
