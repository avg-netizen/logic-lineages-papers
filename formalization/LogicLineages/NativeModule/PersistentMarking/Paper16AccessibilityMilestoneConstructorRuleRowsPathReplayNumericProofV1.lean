module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayNumericTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveFoldStateEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveNumericSlotsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalSparseAddressPositive (addressPositive callFold)
open NumberedWindowInternalSparseAddressPositiveNumericSlotsProof (foldCall)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathAdvance (advance)
open NumberedWindowInternalSparsePathAdvanceEvaluationProof (actualStep eval4 passes resultValue)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt flagOfCell headTailOfCell)
open NumberedWindowInternalSparsePositiveFold
open NumberedWindowInternalSparsePositiveFoldTargets (encodeScratch)
open NumberedWindowInternalSparsePositiveFoldStateEvaluationProof
  (eval6 vectorFour vectorFive initialValue cursorValue onCursorValue updateValue)
open NumberedWindowPairAlgorithm (pair)
open Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayNumericTargetsV1

private theorem advanceEqual (p q : Program 5) (L : Program 3) (c t mid h : Nat)
    (same : actualStep p c t h = actualStep q c t h) :
    eval4 (advance p L) c t mid h = eval4 (advance q L) c t mid h := by
  classical
  have eq : passes p L c t mid h ↔ passes q L c t mid h := by simp only [passes,same]
  rw [resultValue,resultValue]
  by_cases good : passes p L c t mid h
  · rw [if_pos good,if_pos (eq.mp good)]
  · rw [if_neg good,if_neg (fun active => good (eq.mpr active))]

private theorem nilStep (p : Program 5) (L : Program 3) (k mid c t start cert : Nat) :
    eval6 (iterateStep p L) k (encodeScratch (pack []) mid) c t start cert = encodeScratch (pack []) mid := by
  unfold eval6 iterateStep
  rw [evalBranch]
  change (if eval6 scratchCursor k (encodeScratch 0 mid) c t start cert = 0 then
    encodeScratch 0 mid else _) = encodeScratch 0 mid
  rw [cursorValue,if_pos rfl]

private theorem consStep (p : Program 5) (L : Program 3) (k mid c t start cert h : Nat) (tail : List Nat) :
    eval6 (iterateStep p L) k (encodeScratch (pack (h::tail)) mid) c t start cert =
      encodeScratch (pack tail) (eval4 (advance p L) c t mid h) := by
  let cursor := pack (h::tail)
  have nonzero : cursor ≠ 0 := Nat.succ_ne_zero _
  have pair := cellAt h (pack tail)
  have indices := headTailOfCell pair
  have good := flagOfCell pair
  unfold eval6 iterateStep
  rw [evalBranch]
  change (if eval6 scratchCursor k (encodeScratch cursor mid) c t start cert = 0 then _
    else eval6 _ k (encodeScratch cursor mid) c t start cert) = _
  rw [cursorValue,if_neg nonzero]
  unfold eval6
  rw [evalBranch]
  change (if eval6 (onCursor cellGood) k (encodeScratch cursor mid) c t start cert = 0 then _
    else eval6 (updateCell p L) k (encodeScratch cursor mid) c t start cert) = _
  rw [onCursorValue,show run cellGood cursor = 1 from good,if_neg (Nat.succ_ne_zero 0),updateValue]
  rw [show run cellHead cursor = h from indices.1,show run cellTail cursor = pack tail from indices.2]

private theorem agreedState (p q : Program 5) (L : Program 3) (c t start : Nat) (hops : List Nat)
    (calls : ∀ h ∈ hops, actualStep p c t h = actualStep q c t h)
    (fuel : Nat) :
    ∃ rest mid, (∀ h ∈ rest, h ∈ hops) ∧
      evaluate (iterateState p L) (fuel ::ᵥ c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil) =
        encodeScratch (pack rest) mid ∧
      evaluate (iterateState q L) (fuel ::ᵥ c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil) =
        encodeScratch (pack rest) mid := by
  induction fuel with
  | zero => exact ⟨hops,start,fun _ h => h,initialValue c t start _,initialValue c t start _⟩
  | succ k ih =>
    obtain ⟨rest,mid,remaining,old,new⟩ := ih
    let P := evaluate (iterateState p L) (k ::ᵥ c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil)
    let Q := evaluate (iterateState q L) (k ::ᵥ c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil)
    change ∃ final value, (∀ h ∈ final, h ∈ hops) ∧
      eval6 (iterateStep p L) k P c t start (pack hops) = encodeScratch (pack final) value ∧
      eval6 (iterateStep q L) k Q c t start (pack hops) = encodeScratch (pack final) value
    dsimp only [P,Q]
    rw [old,new]
    cases rest with
    | nil => exact ⟨[],mid,remaining,nilStep p L k mid c t start _,nilStep q L k mid c t start _⟩
    | cons h tail =>
      let next := eval4 (advance p L) c t mid h
      have same := advanceEqual p q L c t mid h (calls h (remaining h List.mem_cons_self))
      refine ⟨tail,next,fun a ha => remaining a (List.mem_cons_of_mem _ ha),
        consStep p L k mid c t start _ h tail,?_⟩
      rw [consStep,← same]

private theorem chosenEqual (p q : Program 5) (L : Program 3) (c t start : Nat) (hops : List Nat)
    (calls : ∀ h ∈ hops, actualStep p c t h = actualStep q c t h) :
    evaluate (chosenState p L) (c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil) =
      evaluate (chosenState q L) (c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil) := by
  obtain ⟨_,_,_,old,new⟩ := agreedState p q L c t start hops calls (pack hops)
  have expose (r : Program 5) :
      evaluate (chosenState r L) (c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil) =
        evaluate (iterateState r L) (pack hops ::ᵥ c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil) := by
    rw [chosenState,evaluate,vectorFive] <;> rfl
  rw [expose,expose,old,new]

private theorem finishEqual (p q : Program 5) (L : Program 3) (c t start : Nat) (hops : List Nat)
    (calls : ∀ h ∈ hops, actualStep p c t h = actualStep q c t h) :
    evaluate (finish p L) (c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil) =
      evaluate (finish q L) (c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil) := by
  let tape := c ::ᵥ t ::ᵥ start ::ᵥ pack hops ::ᵥ nil
  have expose (r : Program 5) (f : Program 1) :
      evaluate (.composition f (fun _ : Fin 1 => chosenState r L)) tape =
        run f (evaluate (chosenState r L) tape) := by
    rw [evaluate,vectorOne] <;> rfl
  unfold tape at expose
  simp only [finish,evalBranch,expose,chosenEqual p q L c t start hops calls]

private theorem positiveEqual (p q : Program 5) (L : Program 3) (c t s u : Nat) (hops : List Nat)
    (calls : ∀ h ∈ hops, actualStep p c t h = actualStep q c t h) :
    evaluate (positive p L) (c ::ᵥ t ::ᵥ s ::ᵥ pack hops ::ᵥ u ::ᵥ nil) =
      evaluate (positive q L) (c ::ᵥ t ::ᵥ s ::ᵥ pack hops ::ᵥ u ::ᵥ nil) := by
  let tape := c ::ᵥ t ::ᵥ s ::ᵥ pack hops ::ᵥ u ::ᵥ nil
  have expose (r : Program 5) :
      evaluate (chosenWalk r L) tape = evaluate (finish r L) (c ::ᵥ t ::ᵥ (s+1) ::ᵥ pack hops ::ᵥ nil) := by
    rw [chosenWalk,evaluate,vectorFour] <;> rfl
  let goal : Program 5 := .composition .succ (fun _ : Fin 1 => .projection 4)
  have read (r : Program 5) :
      evaluate (.composition equalityTest ![chosenWalk r L,goal]) tape =
        evaluate equalityTest (evaluate (chosenWalk r L) tape ::ᵥ evaluate goal tape ::ᵥ nil) := by
    rw [evaluate,vectorTwo] <;> rfl
  unfold goal at read
  unfold tape at expose read
  simp only [positive,conjunctionEvaluation,read,expose,finishEqual p q L c t (s+1) hops calls]

theorem exact_NumericPathReplay : NumericPathReplay := by
  intro p q cv tv L x y hops agrees
  have same : evaluate (callFold p L) (x ::ᵥ pack hops ::ᵥ y ::ᵥ nil) =
      evaluate (callFold q L) (x ::ᵥ pack hops ::ᵥ y ::ᵥ nil) := by
    rw [foldCall,foldCall]
    exact positiveEqual p q L _ _ _ _ hops (agrees _ _)
  simp only [addressPositive,conjunctionEvaluation,same]

#print axioms exact_NumericPathReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsPathReplayNumericProofV1
