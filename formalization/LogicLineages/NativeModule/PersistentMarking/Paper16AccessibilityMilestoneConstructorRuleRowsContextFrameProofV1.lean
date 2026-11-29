module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import Mathlib.Data.List.TakeDrop

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (conjunction constantZero)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo vectorThree)
open List.Vector
open NumberedWindowFieldAlgorithm (pack packNode unpackNode)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowRawContextAlgorithm (Frame focus context next)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowInternalAuxExchangeMemoStepDataProof (conjunctionOne)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation compositeTwo)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePathEnvelope (applyUnary cursor field nodeGood run)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue nodeArity)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot sameSlot encodeFrame)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (atSlot tape sameSlotOne)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus encodePair)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusProofV1 (exact_ContextFocusCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1

private def atField (xs : List Nat) (i : Nat) : Nat := (xs.drop i).headD 0

private theorem tailPacked (xs : List Nat) : run cellTail (pack xs) = pack xs.tail := by
  cases xs with
  | nil => rfl
  | cons a xs => exact (headTailOfCell (cellAt a (pack xs))).2

private theorem headPacked (xs : List Nat) : run cellHead (pack xs) = xs.headD 0 := by
  cases xs with
  | nil => rfl
  | cons a xs => exact (headTailOfCell (cellAt a (pack xs))).1

private theorem cursorPacked (i : Nat) (xs : List Nat) :
    run (cursor i) (pack xs) = pack (xs.tail.drop i) := by
  induction i with
  | zero => exact tailPacked xs
  | succ i ih =>
    rw [cursor,applyValue,ih,tailPacked,List.tail_drop_eq_drop_tail]
    cases xs.tail with
    | nil => simp
    | cons a as => rfl

private theorem fieldValue {n t : Nat} {xs : List Nat} (h : unpackNode n = some (t,xs)) (i : Nat) :
    run (field i) n = atField xs i := by
  rw [codeOfNode h]
  change run (field i) (pack (t :: xs)) = _
  rw [field,applyValue,cursorPacked,headPacked]
  rfl

private theorem shape (t arity n : Nat) :
    run (nodeGood (literal 1 t) arity) n = 1 ↔
      ∃ xs, unpackNode n = some (t,xs) ∧ xs.length = arity :=
  nodeArity _ _ _ _ (literalEvaluation 1 t (n ::ᵥ nil))

private theorem shapeBit (t arity n : Nat) :
    run (nodeGood (literal 1 t) arity) n = 0 ∨ run (nodeGood (literal 1 t) arity) n = 1 := by
  unfold run nodeGood
  rw [conjunctionEvaluation]
  split <;> simp

private theorem witnessEval (t q w r : Nat) : evaluate (frameWitness t) (tape q w r) =
    @ite Nat (∃ i k, unpackNode w = some (t,[i,k])) (Classical.propDecidable _) 1 0 := by
  rw [frameWitness,atSlot]
  change run (nodeGood (literal 1 t) 2) w = _
  have found : run (nodeGood (literal 1 t) 2) w = 1 ↔ ∃ i k, unpackNode w = some (t,[i,k]) := by
    rw [shape]
    constructor
    · rintro ⟨fs,h,len⟩
      rw [List.eq_getElem_of_length_eq_two fs len] at h
      exact ⟨_,_,h⟩
    · rintro ⟨i,k,h⟩
      exact ⟨[i,k],h,rfl⟩
  rcases shapeBit t 2 w with h | h
  · rw [h,if_neg (fun a => by have one := found.mpr a; omega)]
  · rw [h,if_pos (found.mp h)]

private theorem keptEval (ks : List Nat) (q w r : Nat) :
    evaluate (fixedSlots ks) (tape q w r) = 1 ↔
      ∀ i ∈ ks, run (field i) q = run (field i) r := by
  induction ks with
  | nil => simp [fixedSlots,literalEvaluation]
  | cons k ks ih => simp only [fixedSlots,conjunctionOne,sameSlotOne,ih,List.forall_mem_cons]; rfl

private theorem framesEval (t arity : Nat) (ks : List Nat) (q w r : Nat) :
    evaluate (frameFields t arity ks) (tape q w r) = 1 ↔
      (∃ xs, unpackNode q = some (t,xs) ∧ xs.length = arity) ∧
      (∃ ys, unpackNode r = some (t,ys) ∧ ys.length = arity) ∧
      ∀ i ∈ ks, run (field i) q = run (field i) r := by
  simp only [frameFields,conjunctionOne,atSlot,keptEval]
  change (run (nodeGood (literal 1 t) arity) q = 1 ∧
    run (nodeGood (literal 1 t) arity) r = 1 ∧ _) ↔ _
  rw [shape,shape]

private theorem emitEval (a k b : Nat) :
    evaluate emitChildren ((pair a b+1) ::ᵥ k ::ᵥ nil) = encodeFrame (some (a,k,b)) := by
  have read := headTailOfCell (cellAt a b)
  have cellValue (p : Program 1) : evaluate (.composition p ![.projection 0])
      ((pair a b+1) ::ᵥ k ::ᵥ nil) = run p (pair a b+1) := by
    rw [evaluate,vectorOne]
    rfl
  have con (p q : Program 2) (v : List.Vector Nat 2) :
      evaluate (consOf p q) v = pair (evaluate p v) (evaluate q v)+1 := by
    rw [consOf,compositeTwo]
    exact consValue _ _
  rw [emitChildren,evaluate,vectorOne]
  simp only [con,cellValue,read.1,read.2]
  rfl

private theorem childEval (slot q w r t : Nat) (xs ys : List Nat) (i k : Nat)
    (hq : unpackNode q = some (t,xs)) (hw : unpackNode w = some (i,[slot,k]))
    (hr : unpackNode r = some (t,ys)) (j : Nat) :
    evaluate (childFrame j) (tape q w r) =
      encodeFrame ((focus slot (atField xs j) (atField ys j)).map (fun p => (p.1,k,p.2))) := by
  rw [childFrame,evaluate,vectorTwo]
  change evaluate (InternalAcceptance.branch (.projection 0) (constantZero 2) emitChildren)
    (evaluate (pairedChildren j) (tape q w r) ::ᵥ evaluate (frameSlot 1 1) (tape q w r) ::ᵥ nil) = _
  rw [pairedChildren,evaluate,vectorThree]
  change evaluate (InternalAcceptance.branch (.projection 0) (constantZero 2) emitChildren)
    (evaluate contextFocus (evaluate (frameSlot 0 1) (tape q w r) ::ᵥ
      evaluate (frameSlot j 0) (tape q w r) ::ᵥ evaluate (frameSlot j 2) (tape q w r) ::ᵥ nil) ::ᵥ
      evaluate (frameSlot 1 1) (tape q w r) ::ᵥ nil) = _
  simp only [frameSlot,atSlot]
  change evaluate (InternalAcceptance.branch (.projection 0) (constantZero 2) emitChildren)
    (evaluate contextFocus (run (field 0) w ::ᵥ run (field j) q ::ᵥ run (field j) r ::ᵥ nil) ::ᵥ
      run (field 1) w ::ᵥ nil) = _
  rw [fieldValue hw 0,fieldValue hw 1,fieldValue hq,fieldValue hr]
  change evaluate (InternalAcceptance.branch (.projection 0) (constantZero 2) emitChildren)
    (evaluate contextFocus (slot ::ᵥ atField xs j ::ᵥ atField ys j ::ᵥ nil) ::ᵥ k ::ᵥ nil) = _
  rw [exact_ContextFocusCalibration]
  cases focus slot (atField xs j) (atField ys j) with
  | none => rfl
  | some p =>
    obtain ⟨a,b⟩ := p
    rw [evalBranch]
    change (if pair a b+1 = 0 then 0 else evaluate emitChildren ((pair a b+1) ::ᵥ k ::ᵥ nil)) = _
    rw [if_neg (Nat.succ_ne_zero _),emitEval]
    rfl

private def frameModel (t arity slot : Nat) (ks : List Nat) (i k q r : Nat) : Option Frame := do
  let (tag,xs) ← unpackNode q
  let (other,ys) ← unpackNode r
  if tag = t ∧ xs.length = arity ∧ other = t ∧ ys.length = arity then
    if ∀ j ∈ ks, atField xs j = atField ys j then
      (focus i (atField xs slot) (atField ys slot)).map (fun p => (p.1,k,p.2))
    else none
  else none

private theorem frameEval (t arity slot : Nat) (ks : List Nat) (q w r tag i k : Nat)
    (hw : unpackNode w = some (tag,[i,k])) :
    evaluate (constructorFrame t arity slot ks) (tape q w r) =
      encodeFrame (frameModel t arity slot ks i k q r) := by
  have controls : evaluate (frameFields t arity ks) (tape q w r) = 0 ∨
      evaluate (frameFields t arity ks) (tape q w r) = 1 := by
    rw [frameFields,conjunctionEvaluation]
    split <;> simp
  rw [constructorFrame,evalBranch]
  rcases controls with zero | one
  · rw [zero,if_pos rfl]
    have notAccepted := fun a => Nat.zero_ne_one (zero.symm.trans ((framesEval t arity ks q w r).mpr a))
    unfold frameModel
    cases hq : unpackNode q with
    | none => rfl
    | some src =>
      cases hr : unpackNode r with
      | none => rfl
      | some dst =>
        obtain ⟨s,xs⟩ := src
        obtain ⟨d,ys⟩ := dst
        simp only [Option.bind_eq_bind,Option.bind_some]
        split
        · rename_i h
          obtain ⟨rfl,hx,rfl,hy⟩ := h
          have noKept : ¬ (∀ j ∈ ks, atField xs j = atField ys j) := by
            intro eq
            apply notAccepted
            exact ⟨⟨xs,hq,hx⟩,⟨ys,hr,hy⟩,fun j h => by rw [fieldValue hq,fieldValue hr]; exact eq j h⟩
          rw [if_neg noKept]
          rfl
        · rfl
  · rw [one,if_neg (by decide : (1 : Nat) ≠ 0)]
    obtain ⟨⟨xs,hq,hx⟩,⟨ys,hr,hy⟩,eq⟩ := (framesEval t arity ks q w r).mp one
    rw [childEval i q w r t xs ys tag k hq hw hr slot]
    have kept : ∀ j ∈ ks, atField xs j = atField ys j := by
      intro j mem
      rw [← fieldValue hq,← fieldValue hr]
      exact eq j mem
    simp [frameModel,hq,hr,hx,hy]
    rw [if_pos kept]

private theorem arityFive (xs : List Nat) (h : xs.length = 5) :
    ∃ a b c d e, xs = [a,b,c,d,e] := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,more⟩⟩⟩⟩⟩⟩ <;> simp_all

private theorem modelOrd (i k q r : Nat) : frameModel 4 2 1 [0] i k q r = next 2 [i,k] q r := by
  unfold frameModel next
  cases hq : unpackNode q with
  | none => rfl
  | some src =>
    cases hr : unpackNode r with
    | none => cases src; rfl
    | some dst =>
      obtain ⟨s,xs⟩ := src
      obtain ⟨t,ys⟩ := dst
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      · rename_i h
        obtain ⟨rfl,hx,rfl,hy⟩ := h
        rw [List.eq_getElem_of_length_eq_two xs hx,List.eq_getElem_of_length_eq_two ys hy]
        simp [context,atField]
      · unfold context
        split <;> simp_all

private theorem modelBase (i k q r : Nat) :
    frameModel 5 5 3 [0,1,2,4] i k q r = next 3 [i,k] q r := by
  unfold frameModel next
  cases hq : unpackNode q with
  | none => rfl
  | some src =>
    cases hr : unpackNode r with
    | none => cases src; rfl
    | some dst =>
      obtain ⟨s,xs⟩ := src
      obtain ⟨t,ys⟩ := dst
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      · rename_i h
        obtain ⟨rfl,hx,rfl,hy⟩ := h
        obtain ⟨a,b,c,d,e,rfl⟩ := arityFive xs hx
        obtain ⟨f,g,h,j,l,rfl⟩ := arityFive ys hy
        simp [context,atField,Bool.and_eq_true,and_assoc]
      · unfold context
        split <;> simp_all

private theorem modelExtras (i k q r : Nat) :
    frameModel 5 5 4 [0,1,2,3] i k q r = next 4 [i,k] q r := by
  unfold frameModel next
  cases hq : unpackNode q with
  | none => rfl
  | some src =>
    cases hr : unpackNode r with
    | none => cases src; rfl
    | some dst =>
      obtain ⟨s,xs⟩ := src
      obtain ⟨t,ys⟩ := dst
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      · rename_i h
        obtain ⟨rfl,hx,rfl,hy⟩ := h
        obtain ⟨a,b,c,d,e,rfl⟩ := arityFive xs hx
        obtain ⟨f,g,h,j,l,rfl⟩ := arityFive ys hy
        simp [context,atField,Bool.and_eq_true,and_assoc]
      · unfold context
        split <;> simp_all

theorem exact_ConstructorFrameCalibration : ConstructorFrameCalibration := by
  intro other calibration q w r
  rw [withConstructorFrames,evalBranch,witnessEval]
  by_cases h₂ : ∃ i k, unpackNode w = some (2,[i,k])
  · rw [if_pos h₂,if_neg (by decide : (1 : Nat) ≠ 0)]
    obtain ⟨i,k,parsed⟩ := h₂
    rw [frameEval _ _ _ _ q w r 2 i k parsed,modelOrd]
    simp [fallbackValue,parsed]
  · rw [if_neg h₂,if_pos rfl,evalBranch,witnessEval]
    by_cases h₃ : ∃ i k, unpackNode w = some (3,[i,k])
    · rw [if_pos h₃,if_neg (by decide : (1 : Nat) ≠ 0)]
      obtain ⟨i,k,parsed⟩ := h₃
      rw [frameEval _ _ _ _ q w r 3 i k parsed,modelBase]
      simp [fallbackValue,parsed]
    · rw [if_neg h₃,if_pos rfl,evalBranch,witnessEval]
      by_cases h₄ : ∃ i k, unpackNode w = some (4,[i,k])
      · rw [if_pos h₄,if_neg (by decide : (1 : Nat) ≠ 0)]
        obtain ⟨i,k,parsed⟩ := h₄
        rw [frameEval _ _ _ _ q w r 4 i k parsed,modelExtras]
        simp [fallbackValue,parsed]
      · rw [if_neg h₄,if_pos rfl]
        exact calibration q w r

#print axioms exact_ConstructorFrameCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameProofV1
