module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! Frozen target SHA-256 `27913b82e512534aa5077cd4d6684378478920b4c72319c268599bf30116a05d`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTestEvaluationProof (vectorTwo vectorThree)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1
  (completeContextFrames lambdaAndFunctionFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteProofV1
  (exact_CompleteContextFramesCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersNumericProofV1
  (exact_FocusMemberCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1

private theorem samePair (slot : Nat) (xs : List.Vector Nat 3) :
    evaluate (pairedWith focusChecked slot) xs = evaluate (pairedChildren slot) xs := by
  let reads : Fin 3 → Program 3 := ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]
  change evaluate focusChecked (List.Vector.ofFn (fun i => evaluate (reads i) xs)) =
    evaluate contextFocus (List.Vector.ofFn (fun i => evaluate (reads i) xs))
  rw [vectorThree]
  exact exact_FocusMemberCalibration _ _ _

private theorem sameChildren (slot : Nat) (xs : List.Vector Nat 3) :
    evaluate (childFrameWith focusChecked slot) xs = evaluate (childFrame slot) xs := by
  let emit : Program 2 := branch (.projection 0) (constantZero 2) emitChildren
  change evaluate emit (List.Vector.ofFn (fun i =>
    evaluate (![pairedWith focusChecked slot,frameSlot 1 1] i) xs)) =
    evaluate emit (List.Vector.ofFn (fun i => evaluate (![pairedChildren slot,frameSlot 1 1] i) xs))
  simp only [vectorTwo,Matrix.cons_val_one,Matrix.cons_val_zero,samePair]

private theorem sameConstructor (tag arity slot : Nat) (kept : List Nat) (xs : List.Vector Nat 3) :
    evaluate (constructorFrameWith focusChecked tag arity slot kept) xs =
      evaluate (constructorFrame tag arity slot kept) xs := by
  simp only [constructorFrameWith,constructorFrame,evalBranch,sameChildren]

theorem exact_CompleteMemberFramesCalibration : CompleteMemberFramesCalibration := by
  intro q w r
  rw [← exact_CompleteContextFramesCalibration q w r]
  change evaluate completeMemberFrames (tape q w r) = evaluate completeContextFrames (tape q w r)
  simp only [completeMemberFrames,completeContextFrames,framesWith,withConstructorFrames,
    evalBranch,sameConstructor]

#print axioms exact_CompleteMemberFramesCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesNumericProofV1
