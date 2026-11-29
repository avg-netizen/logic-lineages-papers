module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusNumericTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaLexicalGateNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof

/-! Frozen target SHA-256 `935c3bb0732da64a5a7a38e256e0ea3e46af771d12a7fec2dbc3e52d2dfadcfb`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTestEvaluationProof (vectorOne exactEqualityEvaluation)
open List.Vector
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalBinaryComposition)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowRawContextAlgorithm (focus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersNumericProofV1 (exact_FocusMemberCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (encodePair)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusProofV1 (exact_ContextFocusCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusNumericTargetsV1

private theorem evalOne {n : Nat} (p : Program 1) (f : Fin 1 → Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p f) xs = run p (evaluate (f 0) xs) := by
  rw [evaluate,vectorOne]
  rfl

theorem exact_TypedFocusEvaluation : TypedFocusEvaluation := by
  intro Ann i q r
  let xs : List.Vector Nat 3 := i ::ᵥ q ::ᵥ r ::ᵥ nil
  have selected : evaluate focusChecked xs = encodePair (focus i q r) :=
    (exact_FocusMemberCalibration i q r).trans (exact_ContextFocusCalibration i q r)
  change evaluate (typedFocus Ann) xs = _
  rw [typedFocus,evalBranch,selected]
  change (if evaluate (focusTypeGuard Ann) xs = 0 then 0 else encodePair (focus i q r)) = _
  cases focused : focus i q r with
  | none => simp [filteredFocus,focused,encodePair]
  | some p =>
    obtain ⟨a,b⟩ := p
    have fields := headTailOfCell (cellAt a b)
    have left : evaluate (focusAnnotation Ann cellHead) xs = evaluate Ann (a ::ᵥ nil) := by
      rw [focusAnnotation,evalOne,Matrix.cons_val_zero,evalOne,Matrix.cons_val_zero,selected,focused]
      change run Ann (run cellHead (NumberedWindowPairAlgorithm.pair a b + 1)) = _
      rw [fields.1]
      rfl
    have right : evaluate (focusAnnotation Ann cellTail) xs = evaluate Ann (b ::ᵥ nil) := by
      rw [focusAnnotation,evalOne,Matrix.cons_val_zero,evalOne,Matrix.cons_val_zero,selected,focused]
      change run Ann (run cellTail (NumberedWindowPairAlgorithm.pair a b + 1)) = _
      rw [fields.2]
      rfl
    rw [focusTypeGuard,evalBinaryComposition,left,right,exactEqualityEvaluation]
    by_cases eq : evaluate Ann (a ::ᵥ nil) = evaluate Ann (b ::ᵥ nil)
    · simp [filteredFocus,focused,eq,encodePair,Option.filter]
    · simp [filteredFocus,focused,eq,encodePair,Option.filter]

#print axioms exact_TypedFocusEvaluation
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusNumericProofV1
