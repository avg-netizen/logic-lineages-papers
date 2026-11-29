module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericDefinitions

/-! Frozen target SHA-256 43fc323f469e53c9e7eed0402e19efc1a82d5103abf1055a446144abd60b911e. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowFieldAlgorithm (packNode unpack unpackNode)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ParsedPayloadOnList exact_ScratchAppendOnLists)
open NumberedWindowInternalLiteralCountNumericChecks (exact_OriginalLiteralCountFit)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowMarkRootAlgorithm (guarded)
open NumberedWindowRootDispatchAlgorithm (fixed parts)
open NumberedWindowStatAlgorithm (argsView readPartition replacement replacementLists termCodes)
open NumberedWindowStatRootAlgorithm (rows stat)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1

private theorem unaryEval {n : Nat} (p : Program 1) (a : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a]) v = evaluate p (evaluate a v ::ᵥ nil) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem binaryEval {n : Nat} (p : Program 2) (a b : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) v = evaluate p (evaluate a v ::ᵥ evaluate b v ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem fieldView (q p r : Nat) (i : Fin 3) (n tag : Nat) (fs : List Nat)
    (h : unpackNode ((tape q p r).get i) = some (tag,fs)) :
    evaluate (frameSlot n i) (tape q p r) = fs.getD n 0 := by
  rw [frameSlot,atSlot,codeOfNode h,fieldPacked]
  clear h
  induction n generalizing fs with
  | zero => cases fs <;> rfl
  | succ n ih =>
    cases fs with
    | nil => rfl
    | cons a tail => exact ih tail

private theorem termCodesRead (raw : Nat) (xs : List Nat) (h : termCodes raw = some xs) :
    unpack raw = some xs := by
  unfold termCodes at h
  cases u : unpack raw with
  | none => simp [u] at h
  | some ys =>
    simp only [u,Option.bind_eq_bind,Option.bind_some] at h
    split at h
    · exact congrArg some (Option.some.inj h)
    · simp at h

private theorem argsRead (raw : Nat) (xs : List Nat) (h : argsView raw = some xs) :
    unpack raw = some xs := by
  unfold argsView at h
  split at h
  · exact h
  · simp at h

private theorem partitionRead (part : Nat) (ks rs ads : List Nat) (h : readPartition part = some (ks,rs,ads)) :
    ∃ k r a, unpackNode part = some (0,[k,r,a]) ∧
      unpack k = some ks ∧ unpack r = some rs ∧ unpack a = some ads := by
  cases shape : unpackNode part with
  | none => simp [readPartition,shape] at h
  | some node =>
    obtain ⟨tag,fields⟩ := node
    rcases tag with _ | tag <;>
      rcases fields with _ | ⟨k,_ | ⟨r,_ | ⟨a,_ | ⟨excess,rest⟩⟩⟩⟩ <;>
      simp [readPartition,shape,Option.bind_eq_bind] at h
    cases hk : termCodes k with
    | none => simp [hk] at h
    | some kept =>
      cases hr : termCodes r with
      | none => simp [hk,hr] at h
      | some removed =>
        cases ha : termCodes a with
        | none => simp [hk,hr,ha] at h
        | some added =>
          simp only [hk,hr,ha,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,
            Prod.mk.injEq] at h
          rcases h with ⟨rfl,rfl,rfl⟩
          exact ⟨k,r,a,rfl,termCodesRead k kept hk,termCodesRead r removed hr,termCodesRead a added ha⟩

private theorem replacementRead (src part dst : Nat) (h : replacement src part dst = true) :
    ∃ qs ts k r a ks rs ads,
      unpack src = some qs ∧ unpack dst = some ts ∧ unpackNode part = some (0,[k,r,a]) ∧
      unpack k = some ks ∧ unpack r = some rs ∧ unpack a = some ads ∧
      qs.Perm (ks ++ rs) ∧ ts.Perm (ks ++ ads) ∧ rs ≠ [] := by
  unfold replacement at h
  cases source : argsView src with
  | none => simp [source] at h
  | some qs =>
    cases target : argsView dst with
    | none => simp [source,target] at h
    | some ts =>
      cases partition : readPartition part with
      | none => simp [source,target,partition] at h
      | some lists =>
        obtain ⟨ks,rs,ads⟩ := lists
        simp only [source,target,partition,replacementLists,Prod.fst,Prod.snd,
          Bool.and_eq_true,decide_eq_true_eq,and_assoc] at h
        obtain ⟨first,second,positive,_⟩ := h
        obtain ⟨k,r,a,shape,kept,removed,added⟩ := partitionRead part ks rs ads partition
        have notNil : rs ≠ [] := by
          rintro rfl
          cases positive
        exact ⟨qs,ts,k,r,a,ks,rs,ads,argsRead src qs source,argsRead dst ts target,shape,
          kept,removed,added,first,second,notNil⟩

set_option maxHeartbeats 720000 in
theorem exact_RawStatBagsCheckNumeric : RawStatBagsCheckNumeric := by
  intro entries heads q payload r fields payloadView held
  rcases fields with _ | ⟨part,_ | ⟨excess,rest⟩⟩ <;> simp only [parts,Bool.false_eq_true] at held
  change ((readPartition part).isSome && stat entries heads part q r) = true at held
  simp only [Bool.and_eq_true] at held
  have accepted := held.2
  unfold stat guarded at accepted
  simp only [Bool.and_eq_true,and_assoc] at accepted
  obtain ⟨_,_,route⟩ := accepted
  cases qView : unpackNode q with
  | none => simp [qView] at route
  | some qNode =>
    obtain ⟨qTag,qFields⟩ := qNode
    cases rView : unpackNode r with
    | none => simp [qView,rView] at route
    | some rNode =>
      obtain ⟨rTag,rFields⟩ := rNode
      simp only [qView,rView,Option.any,rows,Bool.and_eq_true,Prod.fst,Prod.snd,and_assoc] at route
      obtain ⟨_,_,_,_,replaced⟩ := route
      let base := qFields.getD 3 0
      let target := rFields.getD 1 0
      obtain ⟨qs,ts,k,r₀,a,ks,rs,ads,src,dst,partition,kept,removed,added,left,right,nonempty⟩ :=
        replacementRead base part target replaced
      let v := tape q payload r
      have baseSlot : evaluate (frameSlot 3 0) v = base :=
        fieldView q payload r 0 3 qTag qFields qView
      have targetSlot : evaluate (frameSlot 1 2) v = target :=
        fieldView q payload r 2 1 rTag rFields rView
      have partSlot : evaluate (frameSlot 0 1) v = part :=
        fieldView q payload r 1 0 4 [part] payloadView
      have partField (i : Fin 3) : evaluate (statPartitionField i) v = ([k,r₀,a].drop i.val).headD 0 := by
        rw [statPartitionField,unaryEval,partSlot]
        change NumberedWindowInternalSparsePathEnvelope.run
          (NumberedWindowInternalSparsePathEnvelope.field i.val) part = _
        rw [codeOfNode partition,fieldPacked]
      have baseList : evaluate statSourceList v = numbersNumber qs := by
        rw [statSourceList,unaryEval,baseSlot]
        exact exact_ParsedPayloadOnList base qs src
      have targetList : evaluate statTargetList v = numbersNumber ts := by
        rw [statTargetList,unaryEval,targetSlot]
        exact exact_ParsedPayloadOnList target ts dst
      have keptValue : evaluate (statPartitionList 0) v = numbersNumber ks := by
        rw [statPartitionList,unaryEval,partField]
        exact exact_ParsedPayloadOnList k ks kept
      have removedValue : evaluate (statPartitionList 1) v = numbersNumber rs := by
        rw [statPartitionList,unaryEval,partField]
        exact exact_ParsedPayloadOnList r₀ rs removed
      have addedValue : evaluate (statPartitionList 2) v = numbersNumber ads := by
        rw [statPartitionList,unaryEval,partField]
        exact exact_ParsedPayloadOnList a ads added
      have leftAppend : evaluate (statPartitionAppend 1) v = numbersNumber (ks ++ rs) := by
        rw [statPartitionAppend,binaryEval,keptValue,removedValue]
        exact exact_ScratchAppendOnLists ks rs
      have rightAppend : evaluate (statPartitionAppend 2) v = numbersNumber (ks ++ ads) := by
        rw [statPartitionAppend,binaryEval,keptValue,addedValue]
        exact exact_ScratchAppendOnLists ks ads
      have first : evaluate statSourcePermutation v = 1 := by
        rw [statSourcePermutation,binaryEval,baseList,leftAppend,exact_OriginalLiteralCountFit qs (ks ++ rs)]
        simp [left]
      have second : evaluate statTargetPermutation v = 1 := by
        rw [statTargetPermutation,binaryEval,targetList,rightAppend,exact_OriginalLiteralCountFit ts (ks ++ ads)]
        simp [right]
      have third : evaluate statRemovedNonempty v = 1 := by
        rw [statRemovedNonempty,binaryEval,removedValue]
        change evaluate _ (0 ::ᵥ numbersNumber rs ::ᵥ nil) = 1
        rw [exactLessThanEvaluation]
        cases rs with
        | nil => exact (nonempty rfl).elim
        | cons h tail => simp [numbersNumber]
      change evaluate rawStatBagsCheck v = 1
      rw [rawStatBagsCheck,conjunctionEvaluation,first,conjunctionEvaluation,second,third] <;> rfl

#print axioms exact_RawStatBagsCheckNumeric

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsNumericProofV1
