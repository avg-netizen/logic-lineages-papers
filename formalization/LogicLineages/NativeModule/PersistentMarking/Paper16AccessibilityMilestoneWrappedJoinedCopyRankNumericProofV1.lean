module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeNumericFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof

/-! Frozen target SHA-256 4b90a7601238d9dcff68145b17685ce7fec8c3a2741a961cc953ef3dfd463415. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyRankNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open InternalAcceptance (branch constantZero)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo vectorThree exactEqualityEvaluation)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowAtomicPositiveTargets (packedAddress)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowCopyAlgorithm (copy copyRows allowedTarget compareRanks rank)
open NumberedWindowFieldAlgorithm (pack packNode unpackNode)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeNumericFieldsProof (exactEmitters)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (run field cursor)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open NumberedWindowMarkRootAlgorithm (guarded)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank rankTable rankQuery rankDispatch headCode)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRankMaskTargetsV1

private theorem unaryEval {n : Nat} (p : Program 1) (a : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a]) v = run p (evaluate a v) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem binaryEval {n : Nat} (p : Program 2) (a b : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) v = evaluate p (evaluate a v ::ᵥ evaluate b v ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem memberValue (codes : List Nat) (key : Nat) :
    run (literalMember codes) key = (decide (key ∈ codes)).toNat := by
  have coded (xs : List Nat) : Encodable.encode xs = numbersNumber xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Encodable.encode_list_cons,Encodable.encode_nat,ih,numbersNumber,Nat.add_comm 1] <;> rfl
  unfold run literalMember
  rw [evaluate,vectorTwo]
  change evaluate scratchMember
    (evaluate (literal 1 (Encodable.encode codes)) (key ::ᵥ nil) ::ᵥ key ::ᵥ nil) = _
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
        exact (yes ((beq_iff_eq.mp e) ▸ hx)).elim
  rw [same]

private theorem rawHead (q tag : Nat) (fields : List Nat) (view : unpackNode q = some (tag,fields)) :
    run (field 0) q = fields.getD 0 0 := by
  rw [codeOfNode view,field,applyValue]
  have whole : run (cursor 0) (packNode tag fields) = pack fields :=
    (headTailOfCell (cellAt tag (pack fields))).2
  rw [whole]
  cases fields with
  | nil => rfl
  | cons x xs => exact (headTailOfCell (cellAt x (pack xs))).1

private theorem headAtAddress (raw : Nat) :
    run headCode (packedAddress 0 0 raw) = run (field 0) raw := by
  rw [headCode,applyValue]
  have first : run (cursor 0) (packedAddress 0 0 raw) = pack [0,0,raw] :=
    (headTailOfCell (cellAt 3 (pack [0,0,raw]))).2
  have second : run (cursor 1) (packedAddress 0 0 raw) = pack [0,raw] := by
    rw [cursor,applyValue,first]
    exact (headTailOfCell (cellAt 0 (pack [0,raw]))).2
  have third : run (cursor 2) (packedAddress 0 0 raw) = pack [raw] := by
    rw [cursor,applyValue,second]
    exact (headTailOfCell (cellAt 0 (pack [raw]))).2
  have slot : run rawLeast (packedAddress 0 0 raw) = raw := by
    rw [rawLeast,field,applyValue,third]
    exact (headTailOfCell (cellAt raw 0)).1
  rw [slot]

private theorem queryValue (code x : Nat) :
    run (rankQuery code) x = if run headCode x = code then 1 else 0 := by
  unfold rankQuery run
  rw [binaryEval,literalEvaluation,exactEqualityEvaluation]

private theorem dispatchValue (rows : List (Nat × Nat)) (x n : Nat)
    (hit : (run headCode x,n) ∈ rows)
    (consistent : ∀ p ∈ rows, p.1 = run headCode x → p.2 = n) :
    run (rankDispatch rows) x = n := by
  induction rows with
  | nil => cases hit
  | cons p more ih =>
    obtain ⟨code,k⟩ := p
    have branchValue := evalBranch (rankQuery code) (rankDispatch more) (literal 1 k) (x ::ᵥ nil)
    change run (branch (rankQuery code) (rankDispatch more) (literal 1 k)) x =
      (if run (rankQuery code) x = 0 then run (rankDispatch more) x else run (literal 1 k) x) at branchValue
    rw [rankDispatch,branchValue,queryValue]
    by_cases equal : run headCode x = code
    · rw [if_pos equal,if_neg Nat.one_ne_zero]
      change evaluate (literal 1 k) (x ::ᵥ nil) = n
      rw [literalEvaluation]
      exact consistent (code,k) List.mem_cons_self equal.symm
    · rw [if_neg equal,if_pos rfl]
      apply ih
      · rcases List.mem_cons.mp hit with wrong | later
        · exact (equal (congrArg Prod.fst wrong)).elim
        · exact later
      · intro p hp same
        exact consistent p (List.mem_cons_of_mem _ hp) same

private theorem ranked (S : Spine.Signature) (K : List Ty) (raw f n : Nat)
    (head : run (field 0) raw = f) (listed : f ∈ (fixed S K).window.2)
    (known : rank S.entries f = some n) : run (headRank S K) (packedAddress 0 0 raw) = n := by
  unfold headRank
  apply dispatchValue (rankTable S K)
  · rw [headAtAddress,head]
    exact List.mem_filterMap.mpr ⟨f,listed,by simp [known]⟩
  · intro p hp same
    obtain ⟨v,_,mapped⟩ := List.mem_filterMap.mp hp
    cases result : rank S.entries v with
    | none => simp [result] at mapped
    | some j =>
      have pair : (v,j) = p := by simpa only [result,Option.map_some,Option.some.injEq] using mapped
      have fv : v = f := by simpa only [← pair,headAtAddress,head] using same
      subst v
      have jn : j = n := Option.some.inj (result.symm.trans known)
      exact (congrArg Prod.snd pair).symm.trans jn

private theorem endpointValue (S : Spine.Signature) (K : List Ty) (side : Fin 3)
    (v : List.Vector Nat 3) :
    evaluate (copyEndpointRank S K side) v = run (headRank S K) (packedAddress 0 0 (v.get side)) := by
  rw [copyEndpointRank,unaryEval,copyRankAddress,evaluate,vectorThree]
  change run (headRank S K) (evaluate addressEmitter (0 ::ᵥ 0 ::ᵥ v.get side ::ᵥ nil)) = _
  rw [exactEmitters.1]

private theorem acceptedCopyRanks (S : Spine.Signature) (K : List Ty) (q r : Nat)
    (held : copy S.entries (fixed S K).window.2 q r = true) :
    ∃ f g m n, run (field 0) q = f ∧ run (field 0) r = g ∧
      g ∈ (fixed S K).window.2 ∧ rank S.entries f = some m ∧ rank S.entries g = some n ∧ n < m := by
  unfold copy guarded at held
  simp only [Bool.and_eq_true,and_assoc] at held
  obtain ⟨_,_,checked⟩ := held
  cases atQ : unpackNode q with
  | none => simp [atQ] at checked
  | some a =>
    obtain ⟨tagA,fieldsA⟩ := a
    cases atR : unpackNode r with
    | none => simp [atQ,atR] at checked
    | some b =>
      obtain ⟨tagB,fieldsB⟩ := b
      simp only [atQ,atR,Option.any,copyRows,allowedTarget,compareRanks,Bool.and_eq_true,and_assoc] at checked
      obtain ⟨_,_,_,_,ranks,dest,_⟩ := checked
      let f := fieldsA.getD 0 0
      let g := fieldsB.getD 0 0
      change (rank S.entries f).any (fun a => (rank S.entries g).any (fun b => decide (b < a))) = true at ranks
      cases fm : rank S.entries f with
      | none => simp [fm] at ranks
      | some m =>
        cases gn : rank S.entries g with
        | none => simp [fm,gn] at ranks
        | some n =>
          have lt : n < m := by simpa [fm,gn] using ranks
          exact ⟨f,g,m,n,rawHead q tagA fieldsA atQ,rawHead r tagB fieldsB atR,
            List.contains_iff_mem.mp dest,fm,gn,lt⟩

theorem exact_CopyPhysicalRankMaskNumeric : CopyPhysicalRankMaskNumeric := by
  intro S K q cert r held
  obtain ⟨f,g,m,n,oldHead,newHead,newMember,oldRank,newRank,lt⟩ := acceptedCopyRanks S K q r held
  let v : List.Vector Nat 3 := tape q cert r
  have atQ : v.get 0 = q := rfl
  have atR : v.get 2 = r := rfl
  have member : evaluate (copyRankSourceMember S K) v = (decide (f ∈ (fixed S K).window.2)).toNat := by
    rw [copyRankSourceMember,unaryEval,frameSlot,atSlot,atQ,oldHead,memberValue]
  change evaluate (physicalCopyRankMask S K) v = 1
  rw [physicalCopyRankMask,evalBranch,member]
  by_cases sourceMember : f ∈ (fixed S K).window.2
  · rw [decide_eq_true sourceMember]
    change evaluate (copyRankStrict S K) v = 1
    rw [copyRankStrict,binaryEval,endpointValue,endpointValue,atQ,atR,
      ranked S K q f m oldHead sourceMember oldRank,ranked S K r g n newHead newMember newRank,
      exactLessThanEvaluation,if_pos lt]
  · rw [decide_eq_false sourceMember]
    exact literalEvaluation 3 1 v

#print axioms exact_CopyPhysicalRankMaskNumeric

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyRankNumericProofV1
