module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeColumnStepTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeStepDataProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeMemoStepDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowRawExchangeVerticesCodecProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

/-! All-input argument-column evaluation for the physical original exchange pair stage.
Frozen target SHA-256 `ab9bf5ff24fa321adc9654044488217ac33ea2b1a25b378a485e42d3149eca6b`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeArgsNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (conjunction)
open InternalAcceptanceCalibrationProof (actualConjunctionEvaluation evalBranch)
open NumberedWindowExchangeAlgorithm (argsNext table)
open NumberedWindowExchangeAtoms (HeadPairs)
open NumberedWindowPairAlgorithm (decode)
open NumberedWindowRawExchangeVerticesCodecProof (decoded childKeyLt)
open NumberedWindowInternalAuxExchangeMemoStepTargets (unaryAfter rawSource rawTarget)
open NumberedWindowInternalAuxExchangeMemoStepDataProof (args foundKey unaryValue)
open NumberedWindowInternalSparseFieldCell (chosenCell cellHead cellTail cellGood)
open NumberedWindowInternalSparseFieldCellEvaluationProof (allInput)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (flagOfCell noFlagOfNone headTailOfCell)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeColumnStepTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeStepDataProofV1

private theorem rejected (i old a b : Nat)
    (left : evaluate rawSource (args i old) = a) (right : evaluate rawTarget (args i old) = b)
    (bad : run cellGood a ≠ 1 ∨ run cellGood b ≠ 1) :
    evaluate exchangeArgsStage (args i old) = 0 := by
  rw [exchangeArgsStage,evalBranch,actualConjunctionEvaluation,unaryValue,unaryValue,left,right]
  rcases bad with bad | bad
  · simp [bad] <;> rfl
  · simp [bad] <;> rfl

private theorem accepted (hp : HeadPairs) (i old a b h t j p : Nat)
    (key : decode (i+1) = some (a+1,b+1))
    (oldRows : ExchangeEarlier hp i old)
    (dc : decode a = some (h,t)) (de : decode b = some (j,p)) :
    evaluate exchangeArgsStage (args i old) = (argsNext (table hp (i+1)) (a+1) (b+1)).toNat := by
  let xs := args i old
  obtain ⟨_,x,y⟩ := foundKey i old (a+1) (b+1) key
  have left := (allInput.2 a).trans dc
  have right := (allInput.2 b).trans de
  have before := (decoded key).1
  have hd : evaluate (unaryAfter cellHead rawSource) xs = h := by
    rw [unaryValue,x]
    exact (headTailOfCell left).1
  have tl : evaluate (unaryAfter cellTail rawSource) xs = t := by
    rw [unaryValue,x]
    exact (headTailOfCell left).2
  have hd' : evaluate (unaryAfter cellHead rawTarget) xs = j := by
    rw [unaryValue,y]
    exact (headTailOfCell right).1
  have tl' : evaluate (unaryAfter cellTail rawTarget) xs = p := by
    rw [unaryValue,y]
    exact (headTailOfCell right).2
  have hdKey : NumberedWindowPairAlgorithm.pair h j < i+1 := by
    rw [← before]
    exact childKeyLt (Nat.lt_succ_of_le (decoded dc).2.1) (Nat.le_succ_of_le (decoded de).2.1)
  have tlKey : NumberedWindowPairAlgorithm.pair t p < i+1 := by
    rw [← before]
    exact childKeyLt (Nat.lt_succ_of_le (decoded dc).2.2) (Nat.le_succ_of_le (decoded de).2.2)
  have hdRel := exchangeRelatedValue hp i old _ _ h j hd hd' hdKey oldRows true
  have tlRel := exchangeRelatedValue hp i old _ _ t p tl tl' tlKey oldRows false
  have sameHead := exchangeEqualityValue _ _ xs h j hd hd'
  have sameTail := exchangeEqualityValue _ _ xs t p tl tl'
  rw [exchangeArgsStage,evalBranch,actualConjunctionEvaluation,unaryValue,unaryValue,x,y,
    flagOfCell left,flagOfCell right]
  simp only [true_and,if_true,Nat.one_ne_zero,if_false,argsNext,dc,de,Option.any]
  apply exchangeEitherValue
  · exact exchangeAndValue _ _ _ _ _ hdRel sameTail
  · exact exchangeAndValue _ _ _ _ _ sameHead tlRel

theorem exact_ExchangeArgsStepFit : ExchangeArgsStepFit := by
  intro hp i old a b key rows
  have falseValue : false.toNat = 0 := by decide
  obtain ⟨_,x,y⟩ := foundKey i old a b key
  cases a with
  | zero =>
    have none := noFlagOfNone allInput.1
    exact rejected i old 0 b x y (Or.inl none)
  | succ a =>
    cases b with
    | zero =>
      have none := noFlagOfNone allInput.1
      simpa only [argsNext,falseValue] using rejected i old (a+1) 0 x y (Or.inr none)
    | succ b =>
      cases left : decode a with
      | none =>
        have missing := noFlagOfNone ((allInput.2 a).trans left)
        simpa only [argsNext,left,Option.any,falseValue] using rejected i old (a+1) (b+1) x y (Or.inl missing)
      | some l =>
        obtain ⟨h,t⟩ := l
        cases right : decode b with
        | none =>
          have missing := noFlagOfNone ((allInput.2 b).trans right)
          simpa only [argsNext,left,right,Option.any,falseValue] using rejected i old (a+1) (b+1) x y (Or.inr missing)
        | some r =>
          obtain ⟨j,p⟩ := r
          exact accepted hp i old a b h t j p key rows left right

#print axioms exact_ExchangeArgsStepFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeArgsNumericProofV1
