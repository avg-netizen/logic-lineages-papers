module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationFixedProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumeralEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Closed zero computations give literal proof trees only. Actual arbitrary
position remains in the original calculus fixed-point/shift proof.
Frozen targetb4cd201745bc9aa4a01fa94e7923ef438d5ec7fcc1b085af3c5af053b32c2071. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalNumeralEvaluationProof (actualOriginalNumeralEvaluation)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalLiteralTickIterationFixedProof (exact_OpenTickIterationFixed)
open NumberedWindowInternalLiteralTickIterationProof (shiftLate)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (skipOne focusedPair pairedPrefix contextFocus)
open Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopProofV1 (exact_OpenContextPrefixFromLoop)
open Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem closedZero (p : Program 1)
    (zero : evaluate p (List.Vector.cons 0 List.Vector.nil) = 0) : D B Γ (unary p z z) := by
  let xs := List.Vector.cons 0 List.Vector.nil
  have row := actualOriginalNumeralEvaluation B 1 p xs α
  have args : (fun i : Fin 1 => (numeral (xs.get i) : OTerm α)) = ![z] := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [args,zero] at row
  simp only [unary,programGraph]
  exact row.map (fun d => weakenClosed d Γ)

set_option maxHeartbeats 600000 in
theorem exact_OpenContextFocusAfterDeadSkip : OpenContextFocusAfterDeadSkip := by
  intro B α Γ position left right step
  have fixed : D B Γ (unary skipOne z z) := closedZero skipOne (by rfl)
  have atZero := exact_OpenTickIterationFixed skipOne z position fixed
  have loop := shiftLate skipOne (rawCons left right) z position z step atZero
  have advanced := exact_OpenContextPrefixFromLoop B α Γ (suc position) left right z loop
  have stopped : D B Γ (unary focusedPair z z) := closedZero focusedPair (by rfl)
  apply compositionValue focusedPair (fun _ : Fin 1 => pairedPrefix) z ![suc position,left,right] ![z] stopped
  intro i
  obtain rfl := Fin.eq_zero i
  exact advanced
#print axioms exact_OpenContextFocusAfterDeadSkip
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroProofV1
