module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanNumericProofV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecEvaluationProof

/-! Frozen target SHA-256 b27f68ba5b01bfb0807537cc078e40fb9bed57a04aaf115ba3425bd27b8717f6. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskNumericProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open InternalListCodecEvaluationProof (headEvaluation tailEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowFieldAlgorithm (unpack unpackNode)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ParsedPayloadOnList)
open NumberedWindowInternalSparsePathEnvelope (field run)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowMarkRootAlgorithm (guarded)
open NumberedWindowRootDispatchAlgorithm (parts)
open NumberedWindowStatAlgorithm (mark markHere peel termCodes readPartition argsView replacement replacementLists)
open NumberedWindowStatRootAlgorithm (stat rows)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (either)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomNumericProofV1 (exact_StatAtomicNumeric)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statAtomicOrdinary statAtomicNumbered)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (statPartitionField statPartitionList)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelNumericProofV1 (exact_StatPeelPairNumeric)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (onStatPair statPeelPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanNumericProofV1 (exact_StatRemovalScanNumeric)

private theorem unaryEval {n : Nat} (p : Program 1) (a : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a]) v = evaluate p (evaluate a v ::ᵥ nil) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem binaryEval {n : Nat} (p : Program 2) (a b : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) v = evaluate p (evaluate a v ::ᵥ evaluate b v ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem eitherValue (p q : Program 2) (v : List.Vector Nat 2) :
    evaluate (either p q) v = (evaluate p v == 1 || evaluate q v == 1).toNat := by
  rw [either,evalBranch,evalNormalize,evalNormalize]
  by_cases h : evaluate p v = 1
  · simp [h] <;> rfl
  · have pNo : (evaluate p v == 1) = false := beq_eq_false_iff_ne.mpr h
    by_cases g : evaluate q v = 1
    · simp [h,g,pNo]
    · have qNo : (evaluate q v == 1) = false := beq_eq_false_iff_ne.mpr g
      simp [h,g,pNo,qNo]

theorem exact_StatMarkPairNumeric : StatMarkPairNumeric := by
  intro Decl fit q r
  rw [statMarkPair,unaryEval,exact_StatPeelPairNumeric]
  let p := peel q (q,r)
  change evaluate (onStatPair (either (statAtomicOrdinary Decl) statAtomicNumbered))
    ((1+Nat.pair p.1 p.2) ::ᵥ nil) = (markHere p).toNat
  rw [onStatPair,binaryEval,headEvaluation,tailEvaluation]
  simp only [Nat.add_sub_cancel_left,Nat.unpair_pair]
  rw [eitherValue,exact_StatAtomicNumeric Decl fit p.1 p.2]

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

private theorem partitionRead (part : Nat) (ks rs ads : List Nat) (h : readPartition part = some (ks,rs,ads)) :
    ∃ k r a, unpackNode part = some (0,[k,r,a]) ∧ unpack r = some rs ∧ unpack a = some ads := by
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
          exact ⟨k,r,a,rfl,termCodesRead r removed hr,termCodesRead a added ha⟩

private theorem replacementMarks (src part dst : Nat) (passed : replacement src part dst = true) :
    ∃ kept removed added rs ads, unpackNode part = some (0,[kept,removed,added]) ∧
      unpack removed = some rs ∧ unpack added = some ads ∧
      ads.all (fun a => rs.any (fun b => mark b a)) = true := by
  unfold replacement at passed
  cases qView : argsView src with
  | none => simp [qView] at passed
  | some qs =>
    cases rView : argsView dst with
    | none => simp [qView,rView] at passed
    | some ts =>
      cases partition : readPartition part with
      | none => simp [qView,rView,partition] at passed
      | some lists =>
        obtain ⟨ks,rs,ads⟩ := lists
        simp only [qView,rView,partition,replacementLists,Bool.and_eq_true,and_assoc] at passed
        obtain ⟨kept,removed,added,packed,removedRead,addedRead⟩ := partitionRead part ks rs ads partition
        exact ⟨kept,removed,added,rs,ads,packed,removedRead,addedRead,passed.2.2.2⟩

private theorem statMarks (entries : NumberedWindowCopyAlgorithm.Entries) (heads : List Nat)
    (q part r : Nat) (held : stat entries heads part q r = true) :
    ∃ kept removed added rs ads, unpackNode part = some (0,[kept,removed,added]) ∧
      unpack removed = some rs ∧ unpack added = some ads ∧
      ads.all (fun a => rs.any (fun b => mark b a)) = true := by
  unfold stat guarded at held
  simp only [Bool.and_eq_true,and_assoc] at held
  rcases held with ⟨_,_,check⟩
  cases src : unpackNode q with
  | none => simp [src] at check
  | some a =>
    obtain ⟨qt,qf⟩ := a
    cases dst : unpackNode r with
    | none => simp [src,dst] at check
    | some b =>
      obtain ⟨rt,rf⟩ := b
      simp only [src,dst,Option.any,rows,Bool.and_eq_true,Prod.fst,Prod.snd,and_assoc] at check
      exact replacementMarks (qf.getD 3 0) part (rf.getD 1 0) check.2.2.2.2

set_option maxHeartbeats 760000 in
theorem exact_RawStatMarkCheckNumeric : RawStatMarkCheckNumeric := by
  intro Decl fit entries heads q payload r fields payloadView accepted
  rcases fields with _ | ⟨part,_ | ⟨excess,rest⟩⟩ <;> simp only [parts,Bool.false_eq_true] at accepted
  change ((readPartition part).isSome && stat entries heads part q r) = true at accepted
  simp only [Bool.and_eq_true] at accepted
  obtain ⟨k,removed,added,rs,ads,partView,removedRead,addedRead,covered⟩ :=
    statMarks entries heads q part r accepted.2
  let xs := tape q payload r
  have hasPart : evaluate (frameSlot 0 1) xs = part := by
    rw [frameSlot,atSlot]
    change run (field 0) payload = part
    rw [codeOfNode payloadView,fieldPacked]
    rfl
  have readPart (i : Fin 3) :
      evaluate (statPartitionField i) xs = ([k,removed,added].drop i.val).headD 0 := by
    rw [statPartitionField,unaryEval,hasPart]
    change run (field i.val) part = _
    rw [codeOfNode partView,fieldPacked]
  have adds : evaluate (statPartitionList 2) xs = numbersNumber ads := by
    rw [statPartitionList,unaryEval,readPart]
    exact exact_ParsedPayloadOnList added ads addedRead
  have removes : evaluate (statPartitionList 1) xs = numbersNumber rs := by
    rw [statPartitionList,unaryEval,readPart]
    exact exact_ParsedPayloadOnList removed rs removedRead
  change evaluate (rawStatMarkCheck Decl) xs = 1
  rw [rawStatMarkCheck,binaryEval,adds,removes,exact_StatRemovalScanNumeric]
  have passed : ads.all (fun a => rs.any (fun b => evaluate (statMarkPair Decl) (b ::ᵥ a ::ᵥ nil) == 1)) = true := by
    apply List.all_eq_true.mpr
    intro a hit
    obtain ⟨b,fromRemoved,marked⟩ := List.any_eq_true.mp (List.all_eq_true.mp covered a hit)
    apply List.any_eq_true.mpr
    refine ⟨b,fromRemoved,?_⟩
    simp only [mark,Bool.and_eq_true,and_assoc] at marked
    rw [exact_StatMarkPairNumeric Decl fit b a,marked.2.2]
    rfl
  rw [passed]
  rfl

theorem exact_StatMarkFrontLeafFit : StatMarkFrontLeafFit := by
  intro S K Decl old rules declFit fit tag q payload r fields shape
  have original := fit tag q payload r fields shape
  by_cases active : tag = 4
  · subst tag
    rw [statMarkFrontLeaf,if_pos rfl,conjunctionEvaluation,original]
    cases hit : parts rules q r 4 fields with
    | false => rfl
    | true =>
      have positive := exact_RawStatMarkCheckNumeric Decl declFit S.entries (fixed S K).window.2 q payload r
        fields shape hit
      rw [positive]
      rfl
  · simpa only [statMarkFrontLeaf,if_neg active] using original

#print axioms exact_StatMarkPairNumeric
#print axioms exact_RawStatMarkCheckNumeric
#print axioms exact_StatMarkFrontLeafFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskNumericProofV1
