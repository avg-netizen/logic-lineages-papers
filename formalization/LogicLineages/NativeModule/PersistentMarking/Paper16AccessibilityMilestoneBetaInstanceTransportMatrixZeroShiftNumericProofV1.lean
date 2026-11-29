module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftFitProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundRowsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch actualConjunctionEvaluation)
open InternalApplicationValidityStackEvaluationProof (zeroEvaluation)
open InternalEqualityTestEvaluationProof (vectorTwo vectorThree exactEqualityEvaluation)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (atSlot)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (shiftHitValue)
open NumberedWindowInternalLiteralSingletonBoundRowsNumericProof (exact_ShiftHitAtZero)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftFitProofV2 (exact_MatrixShiftFits)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1

theorem exact_MatrixZeroShiftGuardFit : MatrixZeroShiftGuardFit := by
  intro V fit raw
  have evaluated := fit raw
  unfold run at evaluated ⊢
  rw [zeroShiftGuard,actualConjunctionEvaluation,evaluated]
  cases checked : (syntaxBits raw).1 with
  | false => simp
  | true =>
    have known := (exact_MatrixShiftFits V fit).1 0 0 raw
    change evaluate (matrixShift V) (0 ::ᵥ 0 ::ᵥ raw ::ᵥ nil) = shiftHitValue raw 0 at known
    rw [matrixShift,evalBranch,atSlot] at known
    change (if evaluate V (raw ::ᵥ nil) = 0
      then evaluate (InternalLessThan.constantOne 3) (0 ::ᵥ 0 ::ᵥ raw ::ᵥ nil)
      else evaluate matrixShiftValue (0 ::ᵥ 0 ::ᵥ raw ::ᵥ nil)) = _ at known
    rw [evaluated,checked,exact_ShiftHitAtZero raw checked] at known
    have value : evaluate matrixShiftValue (0 ::ᵥ 0 ::ᵥ raw ::ᵥ nil) = raw+1 := by
      simpa using known
    have zeroOutput : evaluate zeroShiftTerm (raw ::ᵥ nil) = raw+1 := by
      rw [zeroShiftTerm,evaluate,vectorThree]
      change evaluate matrixShiftValue
        (evaluate (InternalAcceptance.constantZero 1) (raw ::ᵥ nil) ::ᵥ
         evaluate (InternalAcceptance.constantZero 1) (raw ::ᵥ nil) ::ᵥ raw ::ᵥ nil) = _
      simpa only [zeroEvaluation] using value
    have test : evaluate zeroShiftTest (raw ::ᵥ nil) = 1 := by
      rw [zeroShiftTest,evaluate,vectorTwo]
      change evaluate InternalEqualityTest.equalityTest
        (evaluate zeroShiftTerm (raw ::ᵥ nil) ::ᵥ (raw+1) ::ᵥ nil) = 1
      rw [zeroOutput,exactEqualityEvaluation,if_pos rfl]
    simp [test]

#print axioms exact_MatrixZeroShiftGuardFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftNumericProofV1
