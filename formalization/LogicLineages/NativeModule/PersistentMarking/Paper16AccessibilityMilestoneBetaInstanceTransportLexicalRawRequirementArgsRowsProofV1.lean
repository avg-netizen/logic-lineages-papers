module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementCodesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecode
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticCodecLaws
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementArgsRowsProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open NumberedWindowLexicalAlgorithm (requirements argsNext table)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowActualPairAlgorithmChecks (currentPair)
open NumberedWindowArithmeticCodecLaws (pairBounds)
open NumberedWindowInternalSparseFieldParser (scratchTable scratchRow atRaw)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail chosenCell)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
  (codeOfCell flagOfCell noFlagOfNone headTailOfCell)
open NumberedWindowInternalSparseFieldCellEvaluationProof (allInput)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorOne)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementCodesProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1

private theorem cellBit (q : Nat) : run cellGood q = 0 ∨ run cellGood q = 1 := by
  unfold run cellGood
  rw [evalBranch]
  split
  · left
    rfl
  · unfold NumberedWindowInternalSparseFieldCell.atPredecessor
    rw [evaluate,vectorOne]
    unfold NumberedWindowInternalSparseDecode.good
    rw [evalBranch]
    split
    · right
      rfl
    · left
      rfl

private theorem childBounds (h t : Nat) : h ≤ pair h t ∧ t ≤ pair h t := by
  rw [← currentPair]
  exact pairBounds h t

set_option maxHeartbeats 520000 in
theorem exact_LexicalArgsRequirementsAtRank (R : Program 4)
    (i : Nat) (ps : List.Vector Nat 2)
    (earlier : ∀ q ≤ i, evaluate (scratchRow requirementBase R) (q ::ᵥ ps) = encodeRequirementRow q) :
    let old := evaluate (scratchTable requirementBase R) (i ::ᵥ ps)
    evaluate requirementArgsRow (i ::ᵥ old ::ᵥ ps) =
      positiveRequirementCode (requirements (i+1)).2 := by
  intro old
  let xs := i ::ᵥ old ::ᵥ ps
  rw [requirementArgsRow,evalBranch,exact_LexicalRequirementAtRaw]
  change (if run cellGood (i+1) = 0 then 0 else _) = _
  cases read : chosenCell (i+1) with
  | none =>
    have off := (cellBit (i+1)).resolve_right (noFlagOfNone read)
    have absent := (allInput.2 i).symm.trans read
    rw [if_pos off]
    simp [requirements,argsNext,absent,positiveRequirementCode] <;> rfl
  | some pair =>
    obtain ⟨head,tail⟩ := pair
    have active := flagOfCell read
    have present := (allInput.2 i).symm.trans read
    have code := codeOfCell read
    have headLess : head < i+1 := code ▸ Nat.lt_succ_of_le (childBounds head tail).1
    have tailLess : tail < i+1 := code ▸ Nat.lt_succ_of_le (childBounds head tail).2
    have hBound := Nat.le_of_lt_succ headLess
    have tBound := Nat.le_of_lt_succ tailLess
    have cells := headTailOfCell read
    have hRead : evaluate (atRaw cellHead) xs = head := by
      rw [exact_LexicalRequirementAtRaw]
      exact cells.1
    have tRead : evaluate (atRaw cellTail) xs = tail := by
      rw [exact_LexicalRequirementAtRaw]
      exact cells.2
    have hRow := exact_LexicalRequirementChild requirementBase R (atRaw cellHead) i head ps hRead hBound
    have tRow := exact_LexicalRequirementChild requirementBase R (atRaw cellTail) i tail ps tRead tBound
    have hGot : evaluate (termRequirements (atRaw cellHead)) xs =
        positiveRequirementCode (requirements head).1 :=
      (exact_LexicalRequirementProjections _ xs head (hRow.trans (earlier head hBound))).1
    have tGot : evaluate (argsRequirements (atRaw cellTail)) xs =
        positiveRequirementCode (requirements tail).2 :=
      (exact_LexicalRequirementProjections _ xs tail (tRow.trans (earlier tail tBound))).2
    rw [active,if_neg (by decide : (1 : Nat) ≠ 0),exact_LexicalComposeTwo,hGot,tGot,exact_LexicalJoin]
    simp only [requirements,argsNext,present,Option.map_some,Option.getD_some,
      exact_LexicalRequirementSourceEarlier headLess,exact_LexicalRequirementSourceEarlier tailLess]

#print axioms exact_LexicalArgsRequirementsAtRank

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementArgsRowsProofV1
