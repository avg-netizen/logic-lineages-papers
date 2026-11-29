module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardNumericProofV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof

/-! Frozen target SHA-256 bb91b83509cb4ed9111b2d875b6bdfd936bf7526017aecfa4a5b730ecc99b1d9. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open InternalAcceptance (conjunction constantZero)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactEqualityEvaluation)
open InternalLessThan (ltTest)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowAtomicRawStepFieldProof (unpackPacked nodePacked codeOfNode)
open NumberedWindowCopyAlgorithm (Entries copy copyRows)
open NumberedWindowFieldAlgorithm (pack packNode unpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ParsedPayloadOnList)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (field cursor run applyUnary nodeGood)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue nodeArity)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot onRaw)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowMarkRootAlgorithm (guarded)
open NumberedWindowOwnerAlgorithm (owner copies)
open NumberedWindowSyntaxAlgorithm (syntaxBits termNext termParts)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardNumericProofV1 (exact_NumericCopyGuard)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations)
open Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerGuardTargetsV1

private theorem bothOne {n : Nat} (p q : Program n) (v : List.Vector Nat n) :
    evaluate (conjunction p q) v = 1 ↔ evaluate p v = 1 ∧ evaluate q v = 1 := by
  rw [conjunctionEvaluation]
  split <;> simp_all

private theorem binaryEval {n : Nat} (p : Program 2) (a b : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) v = evaluate p (evaluate a v ::ᵥ evaluate b v ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem unaryEval {n : Nat} (p : Program 1) (a : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![a]) v = evaluate p (evaluate a v ::ᵥ nil) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem headPacked (xs : List Nat) : run cellHead (pack xs) = xs.headD 0 := by
  cases xs with
  | nil => rfl
  | cons h t => exact (headTailOfCell (cellAt h (pack t))).1

private theorem tailPacked (xs : List Nat) : run cellTail (pack xs) = pack xs.tail := by
  cases xs with
  | nil => rfl
  | cons h t => exact (headTailOfCell (cellAt h (pack t))).2

private theorem dropTail (xs : List Nat) (i : Nat) : (xs.drop i).tail = xs.drop (i+1) := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih => cases xs <;> simp [ih]

private theorem fieldPacked (tag : Nat) (xs : List Nat) (i : Nat) :
    run (field i) (packNode tag xs) = (xs.drop i).headD 0 := by
  have code (n : Nat) : run (cursor n) (packNode tag xs) = pack (xs.drop n) := by
    induction n with
    | zero => exact (headTailOfCell (cellAt tag (pack xs))).2
    | succ n ih => rw [cursor,applyValue,ih,tailPacked,dropTail]
  rw [field,applyValue,code,headPacked]

private theorem headerPacked (tag : Nat) (xs : List Nat) : run (header tag xs.length) (packNode tag xs) = 1 :=
  (nodeArity (literal 1 tag) xs.length (packNode tag xs) tag
    (literalEvaluation 1 tag (packNode tag xs ::ᵥ nil))).2 ⟨xs,nodePacked tag xs,rfl⟩

private theorem endpoint (p : Program 1) (side : Fin 2) (v : List.Vector Nat 2) :
    evaluate (atEndpoint p side) v = run p (v.get side) := by
  rw [atEndpoint,evaluate,vectorOne] <;> rfl

private theorem copyData (entries : Entries) (heads : List Nat) (q r : Nat)
    (held : copy entries heads q r = true) :
    ∃ (f t k bs es g : Nat), q = packNode 5 [f,t,k+1,bs,es] ∧
      r = packNode 4 [g,pack (((declaration g).2).map (owner f k bs es))] := by
  unfold copy guarded at held
  simp only [Bool.and_eq_true,and_assoc] at held
  obtain ⟨qTyped,rTyped,check⟩ := held
  cases qView : unpackNode q with
  | none => simp [qView] at check
  | some a =>
    obtain ⟨qTag,qFields⟩ := a
    cases rView : unpackNode r with
    | none => simp [qView,rView] at check
    | some b =>
      obtain ⟨rTag,rFields⟩ := b
      simp only [qView,rView,Option.any,copyRows,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
        Prod.fst,Prod.snd,and_assoc] at check
      obtain ⟨rfl,rfl,positive,_,owners⟩ := check
      simp only [syntaxBits,termNext,qView,Option.any] at qTyped
      simp only [syntaxBits,termNext,rView,Option.any] at rTyped
      rcases qFields with _ | ⟨f,_ | ⟨t,_ | ⟨label,_ | ⟨bs,_ | ⟨es,_ | ⟨extra,rest⟩⟩⟩⟩⟩⟩ <;>
        simp [termParts] at qTyped
      rcases rFields with _ | ⟨g,_ | ⟨args,_ | ⟨extra,rest⟩⟩⟩ <;> simp [termParts] at rTyped
      cases label with
      | zero => exact (positive rfl).elim
      | succ k =>
        have exactArgs : pack (((declaration g).2).map (owner f k bs es)) = args := owners
        exact ⟨f,t,k,bs,es,g,codeOfNode qView,by rw [exactArgs]; exact codeOfNode rView⟩

private theorem ownerAccepts (f t k bs es domain : Nat) :
    evaluate physicalOwnerCheck (owner f k bs es domain ::ᵥ packNode 5 [f,t,k+1,bs,es] ::ᵥ nil) = 1 := by
  let v : List.Vector Nat 2 := owner f k bs es domain ::ᵥ packNode 5 [f,t,k+1,bs,es] ::ᵥ nil
  have readChild : v.get 0 = packNode 5 [f,domain,k,bs,es] := rfl
  have readOwner : v.get 1 = packNode 5 [f,t,k+1,bs,es] := rfl
  have headerOK : run (header 5 5) (packNode 5 [f,domain,k,bs,es]) = 1 :=
    headerPacked 5 [f,domain,k,bs,es]
  have nextLabel : run (.succ : Program 1) k = k+1 := rfl
  change evaluate physicalOwnerCheck v = 1
  simp only [physicalOwnerCheck,bothOne,ownerFieldEqual,ownerLabelStep,binaryEval,
    endpoint,readChild,readOwner,applyValue,fieldPacked]
  simp only [headerOK,nextLabel,true_and]
  have self (a : Nat) : evaluate equalityTest (a ::ᵥ a ::ᵥ nil) = 1 :=
    (exactEqualityEvaluation a a).trans (if_pos rfl)
  exact ⟨self f,self bs,self es,self (k+1)⟩

set_option maxHeartbeats 600000 in
theorem exact_CopyPhysicalCheckNumeric : CopyPhysicalCheckNumeric := by
  intro entries heads q cert r held
  obtain ⟨f,t,k,bs,es,g,rfl,rfl⟩ := copyData entries heads q r held
  let q := packNode 5 [f,t,k+1,bs,es]
  let owners := ((declaration g).2).map (owner f k bs es)
  let r := packNode 4 [g,pack owners]
  let v : List.Vector Nat 3 := tape q cert r
  have first : v.get 0 = q := rfl
  have last : v.get 2 = r := rfl
  have qHead : run (header 5 5) q = 1 := headerPacked 5 [f,t,k+1,bs,es]
  have rHead : run (header 4 2) r = 1 := headerPacked 4 [g,pack owners]
  have qLabel : evaluate (frameSlot 2 0) v = k+1 := by
    rw [frameSlot,atSlot,first]
    change run (field 2) (packNode 5 [f,t,k+1,bs,es]) = k+1
    rw [fieldPacked] <;> rfl
  have rArgs : evaluate (frameSlot 1 2) v = pack owners := by
    rw [frameSlot,atSlot,last]
    change run (field 1) (packNode 4 [g,pack owners]) = pack owners
    rw [fieldPacked] <;> rfl
  have rootLabel : evaluate physicalCopyLabel v = 1 := by
    rw [physicalCopyLabel,binaryEval,qLabel]
    change evaluate ltTest (0 ::ᵥ (k+1) ::ᵥ nil) = 1
    rw [exactLessThanEvaluation,if_pos (Nat.zero_lt_succ k)]
  have parsed : evaluate (.composition parsedPayload ![frameSlot 1 2]) v = numbersNumber owners := by
    rw [unaryEval,rArgs]
    exact exact_ParsedPayloadOnList (pack owners) owners (unpackPacked owners)
  have all : owners.all (fun child => evaluate physicalOwnerCheck (child ::ᵥ q ::ᵥ nil) == 1) = true := by
    apply List.all_eq_true.mpr
    intro child found
    obtain ⟨domain,_,rfl⟩ := List.mem_map.mp found
    exact beq_iff_eq.mpr (ownerAccepts f t k bs es domain)
  have ownerBag : evaluate physicalCopyBag v = 1 := by
    rw [physicalCopyBag,binaryEval,parsed]
    change evaluate (allCopyRelations physicalOwnerCheck) (numbersNumber owners ::ᵥ q ::ᵥ nil) = 1
    rw [exact_NumericCopyGuard,all] <;> rfl
  change evaluate physicalCopyCheck v = 1
  simp only [physicalCopyCheck,bothOne,atSlot,first,last,qHead,rHead,rootLabel,ownerBag,and_self]

#print axioms exact_CopyPhysicalCheckNumeric

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyOwnerNumericProofV1
