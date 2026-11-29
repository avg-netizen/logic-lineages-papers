module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserStepEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch conjunction constantZero)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactEqualityEvaluation)
open List.Vector
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail chosenCell)
open NumberedWindowInternalSparseFieldCellEvaluationProof (allInput)
open NumberedWindowInternalSparseFieldParserStepEvaluationProof (flagMissing)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparsePathEnvelope (applyUnary run)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt flagOfCell headTailOfCell)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowRawContextAlgorithm (cell skipPair skipPrefix focus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1

private theorem chosen (n : Nat) : chosenCell n = cell n := by
  cases n with
  | zero => exact allInput.1
  | succ n => exact allInput.2 n

private theorem missing {n : Nat} (h : cell n = none) : run cellGood n = 0 := by
  rw [← chosen] at h
  cases n with
  | zero => rfl
  | succ n => exact flagMissing h

private theorem consEval {k : Nat} (f g : Program k) (v : List.Vector Nat k) :
    evaluate (consOf f g) v = pair (evaluate f v) (evaluate g v) + 1 := by
  rw [consOf,evaluate,vectorTwo]
  exact consValue _ _

private theorem equalEval (p : Program 1) (n : Nat) :
    run (equalField p) n =
      if run p (run cellHead n) = run p (run cellTail n) then 1 else 0 := by
  unfold equalField run
  rw [evaluate,vectorTwo]
  change evaluate equalityTest
    (run (applyUnary p cellHead) n ::ᵥ run (applyUnary p cellTail) n ::ᵥ nil) = _
  rw [applyValue,applyValue,exactEqualityEvaluation]
  rfl

private theorem bothEval (n : Nat) : run bothCells n =
    if run cellGood (run cellHead n) = 1 ∧ run cellGood (run cellTail n) = 1 then 1 else 0 := by
  unfold bothCells
  show evaluate _ (n ::ᵥ nil) = _
  rw [conjunctionEvaluation]
  change (if run (applyUnary cellGood cellHead) n = 1 ∧
    run (applyUnary cellGood cellTail) n = 1 then 1 else 0) = _
  rw [applyValue,applyValue]

private theorem pairEval (p : Program 1) (n : Nat) :
    run (pairFields p) n = pair (run p (run cellHead n)) (run p (run cellTail n)) + 1 := by
  unfold pairFields
  show evaluate _ (n ::ᵥ nil) = _
  rw [consEval]
  change pair (run (applyUnary p cellHead) n) (run (applyUnary p cellTail) n) + 1 = _
  rw [applyValue,applyValue]

private theorem branchEval (p out : Program 1) (n : Nat) :
    run (branch (conjunction bothCells (equalField p)) (constantZero 1) (pairFields out)) n =
      if run bothCells n = 1 ∧ run (equalField p) n = 1 then run (pairFields out) n else 0 := by
  show evaluate _ (n ::ᵥ nil) = _
  rw [evalBranch,conjunctionEvaluation]
  change (if (if run bothCells n = 1 ∧ run (equalField p) n = 1 then 1 else 0) = 0
    then 0 else run (pairFields out) n) = _
  split_ifs <;> simp_all

private def choosePair (test output : Nat × Nat → Nat) (p : Option (Nat × Nat)) :
    Option (Nat × Nat) := do
  let (q,r) ← p
  let a ← cell q
  let b ← cell r
  if test a == test b then some (output a,output b) else none

set_option maxHeartbeats 600000 in
private theorem choiceEval (test output : Nat × Nat → Nat) (p out : Program 1)
    (testAt : ∀ n t, cell n = some t → run p n = test t)
    (outAt : ∀ n t, cell n = some t → run out n = output t)
    (state : Option (Nat × Nat)) :
    run (branch (conjunction bothCells (equalField p)) (constantZero 1) (pairFields out))
      (encodePair state) = encodePair (choosePair test output state) := by
  rw [branchEval,bothEval,equalEval,pairEval]
  cases state with
  | none => rfl
  | some state =>
    obtain ⟨q,r⟩ := state
    change (if (if run cellGood (run cellHead (pair q r+1)) = 1 ∧
        run cellGood (run cellTail (pair q r+1)) = 1 then 1 else 0) = 1 ∧
        (if run p (run cellHead (pair q r+1)) = run p (run cellTail (pair q r+1)) then 1 else 0) = 1
      then pair (run out (run cellHead (pair q r+1))) (run out (run cellTail (pair q r+1)))+1 else 0) = _
    obtain ⟨lo,hi⟩ := headTailOfCell (cellAt q r)
    simp only [lo,hi]
    cases l : cell q with
    | none => simp [missing l,choosePair,l,encodePair]
    | some a =>
      cases h : cell r with
      | none => simp [missing h,choosePair,l,h,encodePair]
      | some b =>
        obtain ⟨a,as⟩ := a
        obtain ⟨b,bs⟩ := b
        have fa := flagOfCell ((chosen q).trans l)
        have fb := flagOfCell ((chosen r).trans h)
        rw [fa,fb,testAt q (a,as) l,testAt r (b,bs) h,outAt q (a,as) l,outAt r (b,bs) h]
        by_cases eq : test (a,as) = test (b,bs)
        · simp [choosePair,l,h,eq,encodePair]
        · simp [choosePair,l,h,eq,encodePair]

private theorem headAt (n : Nat) (t : Nat × Nat) (h : cell n = some t) :
    run cellHead n = t.1 := by
  obtain ⟨a,b⟩ := t
  exact (headTailOfCell ((chosen n).trans h)).1

private theorem tailAt (n : Nat) (t : Nat × Nat) (h : cell n = some t) :
    run cellTail n = t.2 := by
  obtain ⟨a,b⟩ := t
  exact (headTailOfCell ((chosen n).trans h)).2

theorem skipEvaluation (p : Option (Nat × Nat)) :
    run skipOne (encodePair p) = encodePair (skipPair p) := by
  rw [skipOne,choiceEval Prod.fst Prod.snd _ _ headAt tailAt]
  cases p with
  | none => rfl
  | some p =>
    obtain ⟨q,r⟩ := p
    unfold choosePair skipPair
    cases cell q <;> cases cell r <;> rfl

private theorem skipCommutes (i : Nat) (p : Option (Nat × Nat)) :
    skipPair (skipPrefix i p) = skipPrefix i (skipPair p) := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih => exact ih (skipPair p)

theorem prefixEvaluation (i q r : Nat) :
    evaluate pairedPrefix (i ::ᵥ q ::ᵥ r ::ᵥ nil) = encodePair (skipPrefix i (some (q,r))) := by
  induction i with
  | zero =>
    change evaluate (consOf (.projection 0) (.projection 1)) (q ::ᵥ r ::ᵥ nil) = _
    rw [consEval]
    rfl
  | succ i ih =>
    change evaluate skipOne
      (List.Vector.ofFn (fun _ : Fin 1 => evaluate pairedPrefix (i ::ᵥ q ::ᵥ r ::ᵥ nil))) = _
    rw [vectorOne,ih]
    change run skipOne (encodePair (skipPrefix i (some (q,r)))) = _
    rw [skipEvaluation,skipCommutes]
    rfl

theorem exact_ContextFocusCalibration : ContextFocusCalibration := by
  intro i q r
  change evaluate focusedPair (List.Vector.ofFn fun _ : Fin 1 =>
    evaluate pairedPrefix (i ::ᵥ q ::ᵥ r ::ᵥ nil)) = _
  rw [vectorOne,prefixEvaluation]
  change run focusedPair (encodePair (skipPrefix i (some (q,r)))) = _
  rw [focusedPair,choiceEval Prod.snd Prod.fst _ _ tailAt headAt]
  unfold choosePair focus
  cases skipPrefix i (some (q,r)) with
  | none => rfl
  | some p =>
    obtain ⟨q,r⟩ := p
    cases cell q <;> cases cell r <;> rfl

#print axioms skipEvaluation
#print axioms prefixEvaluation
#print axioms exact_ContextFocusCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusProofV1
