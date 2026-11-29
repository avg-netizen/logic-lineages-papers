module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOrderedMinimumNumericStepProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof

/-! Numeric typed parser. Frozen target SHA-256
`2312995858d79add6ad38968ac491e46023f2b7b8c7a7d65a3ff769cfe9f46fe`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextNumericProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (actualConjunctionEvaluation evalBranch)
open ID1Completion.InternalApplicationValidityStackEvaluationProof (oneEvaluation)
open ID1Completion.InternalEqualityTestEvaluationProof (exactPredecessorEvaluation)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalRawListRecursionEvaluationProof (actualRawListRecursionEvaluation)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowAddressAlgorithm (typeBit contextView)
open NumberedWindowFieldAlgorithm (unpack)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualTypeGuard)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_ActualEncodedOutput)
open NumberedWindowInternalSparseFieldParserTargets (encodeResult)
open NumberedWindowInternalSparseOrderedMinimumNumericStepProof (unaryValue)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1

private theorem foldTypes (TV : Program 1) (fit : ActualTypeGuard TV) (xs : List Nat) :
    evaluate (contextTypeFold TV) (numbersNumber xs ::ᵥ nil) = (xs.all typeBit).toNat := by
  rw [contextTypeFold,actualRawListRecursionEvaluation 0,numbersRoundTrip,Option.getD_some]
  induction xs with
  | nil => exact oneEvaluation nil
  | cons h tail ih =>
    change evaluate (contextTypeStep TV)
      (h ::ᵥ tail.foldr (fun a r => evaluate (contextTypeStep TV) (a ::ᵥ r ::ᵥ nil))
        (evaluate (constantOne 0) nil) ::ᵥ nil) = ((typeBit h) && tail.all typeBit).toNat
    rw [ih,contextTypeStep,actualConjunctionEvaluation]
    have head : evaluate (.composition TV (fun _ : Fin 1 => .projection (0 : Fin 2)))
        (h ::ᵥ (tail.all typeBit).toNat ::ᵥ nil) = (typeBit h).toNat := by
      rw [unaryValue]
      exact fit h
    rw [head]
    change (if (typeBit h).toNat = 1 ∧ (tail.all typeBit).toNat = 1 then 1 else 0) = _
    cases typeBit h <;> cases tail.all typeBit <;> decide

theorem exact_TypedContextGuardCalibrated : TypedContextGuardCalibrated := by
  intro TV fit ctx
  rw [typedContextGuard,evalBranch,exact_ActualEncodedOutput]
  cases decoded : unpack ctx with
  | none =>
    have origin : contextView ctx = none := by simp [contextView,decoded]
    rw [origin]
    rfl
  | some xs =>
    simp only [decoded,encodeResult]
    change (if numbersNumber xs + 1 = 0 then _ else
      evaluate (applyUnary (contextTypeFold TV) parsedPredecessor) (ctx ::ᵥ nil)) = _
    rw [if_neg (by omega)]
    have payload : evaluate parsedPredecessor (ctx ::ᵥ nil) = numbersNumber xs := by
      change evaluate (applyUnary ID1Completion.InternalEqualityTest.predecessor parser) (ctx ::ᵥ nil) = _
      rw [applyUnary,unaryValue,exactPredecessorEvaluation,exact_ActualEncodedOutput,decoded]
      rfl
    have main : evaluate (applyUnary (contextTypeFold TV) parsedPredecessor) (ctx ::ᵥ nil) =
        evaluate (contextTypeFold TV) (numbersNumber xs ::ᵥ nil) := by
      rw [applyUnary,unaryValue,payload]
    rw [main,foldTypes TV fit]
    have view : contextView ctx = if xs.all typeBit then some xs else none := by
      unfold contextView
      rw [decoded]
      rfl
    rw [view]
    cases allEntries : xs.all typeBit <;> rfl

#print axioms exact_TypedContextGuardCalibrated

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextNumericProofV1
