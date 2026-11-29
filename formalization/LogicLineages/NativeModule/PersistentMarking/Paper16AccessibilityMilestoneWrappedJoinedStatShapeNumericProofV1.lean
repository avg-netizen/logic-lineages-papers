module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof

/-! Frozen target SHA-256 d89d802f971da7beec22cdfb9753d42fd3042a434ffd4882c774365f3a06eca3. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open InternalLessThan (ltTest)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode nodePacked)
open NumberedWindowFieldAlgorithm (packNode unpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowMarkRootAlgorithm (guarded)
open NumberedWindowRootDispatchAlgorithm (fixed parts)
open NumberedWindowStatAlgorithm (readPartition)
open NumberedWindowStatRootAlgorithm (rows stat)
open NumberedWindowSyntaxAlgorithm (syntaxBits termNext termParts)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1 (physicalCopyLabel)
open Paper16AccessibilityMilestoneWrappedJoinedStatShapeTargetsV1

private theorem unaryEval {n : Nat} (p : Program 1) (a : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a]) v = evaluate p (evaluate a v ::ᵥ nil) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem binaryEval {n : Nat} (p : Program 2) (a b : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) v = evaluate p (evaluate a v ::ᵥ evaluate b v ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem headerValue (tag : Nat) (fs : List Nat) :
    run (header tag fs.length) (packNode tag fs) = 1 :=
  (nodeArity (literal 1 tag) fs.length (packNode tag fs) tag
    (literalEvaluation 1 tag (packNode tag fs ::ᵥ nil))).2 ⟨fs,nodePacked tag fs,rfl⟩

private theorem partShape (part : Nat) (opened : (readPartition part).isSome = true) :
    ∃ k r a, unpackNode part = some (0,[k,r,a]) := by
  cases shape : unpackNode part with
  | none => simp [readPartition,shape] at opened
  | some node =>
    obtain ⟨tag,fields⟩ := node
    rcases tag with _ | tag <;>
      rcases fields with _ | ⟨k,_ | ⟨r,_ | ⟨a,_ | ⟨extra,tail⟩⟩⟩⟩ <;>
      simp [readPartition,shape,Option.bind_eq_bind] at opened
    exact ⟨k,r,a,rfl⟩

set_option maxHeartbeats 610000 in
theorem exact_RawStatShapeCheckNumeric : RawStatShapeCheckNumeric := by
  intro entries heads q payload r fields payloadView held
  rcases fields with _ | ⟨part,_ | ⟨excess,rest⟩⟩ <;> simp only [parts,Bool.false_eq_true] at held
  change ((readPartition part).isSome && stat entries heads part q r) = true at held
  simp only [Bool.and_eq_true] at held
  obtain ⟨partRead,accepted⟩ := held
  obtain ⟨kept,removed,added,packedPart⟩ := partShape part partRead
  unfold stat guarded at accepted
  simp only [Bool.and_eq_true,and_assoc] at accepted
  obtain ⟨qTyped,rTyped,route⟩ := accepted
  cases qView : unpackNode q with
  | none => simp [qView] at route
  | some qNode =>
    obtain ⟨qTag,qFields⟩ := qNode
    cases rView : unpackNode r with
    | none => simp [qView,rView] at route
    | some rNode =>
      obtain ⟨rTag,rFields⟩ := rNode
      simp only [qView,rView,Option.any,rows,Bool.and_eq_true,Prod.fst,Prod.snd,and_assoc,
        beq_iff_eq,bne_iff_ne] at route
      obtain ⟨rfl,rfl,positive,_,_⟩ := route
      simp only [syntaxBits,termNext,qView,Option.any] at qTyped
      simp only [syntaxBits,termNext,rView,Option.any] at rTyped
      rcases qFields with _ | ⟨f,_ | ⟨ann,_ | ⟨label,_ | ⟨base,_ | ⟨extra,_ | ⟨excess,rest⟩⟩⟩⟩⟩⟩ <;>
        simp [termParts] at qTyped
      rcases rFields with _ | ⟨g,_ | ⟨target,_ | ⟨excess,rest⟩⟩⟩ <;> simp [termParts] at rTyped
      let v := tape q payload r
      have projected : v.get 1 = payload := rfl
      have qField : evaluate (frameSlot 2 0) v = label := by
        rw [frameSlot,atSlot]
        change run _ q = _
        rw [codeOfNode qView,fieldPacked]
        rfl
      have partField : evaluate (frameSlot 0 1) v = part := by
        rw [frameSlot,atSlot,projected,codeOfNode payloadView,fieldPacked]
        rfl
      have labelCheck : evaluate physicalCopyLabel v = 1 := by
        rw [physicalCopyLabel,binaryEval,qField]
        change evaluate ltTest (0 ::ᵥ label ::ᵥ nil) = 1
        change label ≠ 0 at positive
        rw [exactLessThanEvaluation,if_pos (Nat.pos_of_ne_zero positive)]
      have partCheck : evaluate statPartitionHeader v = 1 := by
        rw [statPartitionHeader,unaryEval,partField]
        change run (header 0 3) part = 1
        rw [codeOfNode packedPart]
        exact headerValue 0 [kept,removed,added]
      have qCheck : run (header 5 5) q = 1 := by
        rw [codeOfNode qView]
        exact headerValue 5 [f,ann,label,base,extra]
      have rCheck : run (header 4 2) r = 1 := by
        rw [codeOfNode rView]
        exact headerValue 4 [g,target]
      have qSlot : v.get 0 = q := rfl
      have rSlot : v.get 2 = r := rfl
      change evaluate rawStatShapeCheck v = 1
      rw [rawStatShapeCheck,conjunctionEvaluation,atSlot,qSlot,qCheck,conjunctionEvaluation,atSlot,rSlot,rCheck,
        conjunctionEvaluation,labelCheck,partCheck] <;> rfl

#print axioms exact_RawStatShapeCheckNumeric

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatShapeNumericProofV1
