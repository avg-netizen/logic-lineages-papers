module

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOrderedMinimumNumericStepProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof

/-! Exact numeric simultaneous matrix cursor. Frozen target SHA-256
`181865783027e82dee7d621a36f54ea85f0bfd53bd65aa7c779f65c1950754c7`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericProofV2

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne)
open ID1Completion.InternalNumericIteration (repeatProgram repeatStep)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (compositeTwo)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseOrderedMinimumNumericStepProof (unaryValue)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePathEnvelope (run applyUnary)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericTargetsV2

private theorem makeCell {n : Nat} (p q : Program n) (xs : List.Vector Nat n) :
    evaluate (consOf p q) xs = cursorCode (evaluate p xs) (evaluate q xs) := by
  rw [consOf,compositeTwo]
  exact consValue _ _

private theorem stepEmpty (excess : Nat) :
    run cursorStep (cursorCode 0 excess) = cursorCode 0 (excess+1) := by
  let state := cursorCode 0 excess
  obtain ⟨head,tail⟩ := headTailOfCell (cellAt 0 excess)
  have addOne : run (applyUnary .succ cellTail) state = excess+1 := by
    change evaluate (.composition .succ (fun _ : Fin 1 => cellTail)) (state ::ᵥ nil) = _
    rw [unaryValue]
    change run cellTail state + 1 = _
    exact congrArg (fun i => i+1) tail
  change evaluate cursorStep (state ::ᵥ nil) = _
  rw [cursorStep,evalBranch]
  change (if run cellHead state = 0 then run (consOf (constantZero 1) (applyUnary .succ cellTail)) state
    else _) = _
  rw [show run cellHead state = 0 from head,if_pos rfl]
  change evaluate (consOf (constantZero 1) (applyUnary .succ cellTail)) (state ::ᵥ nil) = _
  rw [makeCell]
  change cursorCode 0 (run (applyUnary .succ cellTail) state) = _
  rw [addOne]

private theorem stepCons (e : Nat) (es : List Nat) (excess : Nat) :
    run cursorStep (cursorCode (pack (e :: es)) excess) = cursorCode (pack es) excess := by
  let state := cursorCode (pack (e :: es)) excess
  obtain ⟨head,tail⟩ := headTailOfCell (cellAt (pack (e :: es)) excess)
  have remaining : run cellTail (pack (e :: es)) = pack es :=
    (headTailOfCell (cellAt e (pack es))).2
  have pop : run (applyUnary cellTail cellHead) state = pack es := by
    change evaluate (.composition cellTail (fun _ : Fin 1 => cellHead)) (state ::ᵥ nil) = _
    rw [unaryValue]
    change run cellTail (run cellHead state) = _
    rw [show run cellHead state = pack (e :: es) from head,remaining]
  have live : pack (e :: es) ≠ 0 := Nat.succ_ne_zero _
  change evaluate cursorStep (state ::ᵥ nil) = _
  rw [cursorStep,evalBranch]
  change (if run cellHead state = 0 then _
    else run (consOf (applyUnary cellTail cellHead) cellTail) state) = _
  rw [show run cellHead state = pack (e :: es) from head,if_neg live]
  change evaluate (consOf (applyUnary cellTail cellHead) cellTail) (state ::ᵥ nil) = _
  rw [makeCell]
  change cursorCode (run (applyUnary cellTail cellHead) state) (run cellTail state) = _
  rw [pop,show run cellTail state = excess from tail]

private def iter (count initial : Nat) : Nat :=
  evaluate (repeatProgram cursorStep) (count ::ᵥ initial ::ᵥ nil)

private theorem iterAfter (n initial : Nat) :
    iter (n+1) initial = run cursorStep (iter n initial) := by
  change evaluate cursorStep (List.Vector.ofFn (fun _ : Fin 1 => iter n initial)) = _
  rw [vectorOne]
  rfl

private theorem iterFront (n initial : Nat) :
    iter (n+1) initial = iter n (run cursorStep initial) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterAfter,ih]
    exact (iterAfter n (run cursorStep initial)).symm

theorem exact_StackMatrixCursorIteration : StackMatrixCursorIteration := by
  intro entries excess count
  change iter count (cursorCode (pack entries) excess) = _
  induction count generalizing entries excess with
  | zero =>
    simp only [List.drop_zero,Nat.zero_sub,Nat.add_zero] <;> rfl
  | succ n ih =>
    rw [iterFront]
    cases entries with
    | nil =>
      change iter n (run cursorStep (cursorCode 0 excess)) =
        cursorCode 0 (excess+(n+1-0))
      rw [stepEmpty]
      have rest : iter n (cursorCode 0 (excess+1)) = cursorCode 0 (excess+1+n) := by
        simpa only [pack,List.drop_nil,List.length_nil,Nat.sub_zero] using ih [] (excess+1)
      rw [rest]
      congr 1
      omega
    | cons h es =>
      rw [stepCons]
      have suffix : List.drop (n+1) (h :: es) = List.drop n es := by simp
      have difference : n+1 - (h :: es).length = n - es.length := by
        simp only [List.length_cons]
        omega
      rw [suffix,difference]
      exact ih es excess

#print axioms exact_StackMatrixCursorIteration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericProofV2
