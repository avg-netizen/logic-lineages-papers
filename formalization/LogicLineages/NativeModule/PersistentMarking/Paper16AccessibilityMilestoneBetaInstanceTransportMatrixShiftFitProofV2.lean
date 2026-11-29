module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundNumericProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowShiftChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftFitProofV2

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalApplicationValidityStackEvaluationProof (oneEvaluation zeroEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne vectorThree)
open NumberedWindowSyntax (NTerm NArgs shift shiftArgs)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs decodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticSyntaxAlgorithmChecks (exact_ExactTermArgsGuards)
open NumberedWindowShiftChecks (exact_ShiftOutput)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (atSlot)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (shiftHitValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsProofV2 (exact_MatrixNumericRows)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundNumericProofV2 (exact_MatrixBoundShiftValue)

private theorem boundValue (amount cutoff : Nat) (ty : Ty) (index : Nat) :
    matrixTermValue matrixShiftBound amount cutoff (encodeTerm (.bound ty index)) =
      encodeTerm (shift amount cutoff (.bound ty index)) := by
  simp only [shift,encodeTerm,exact_ExactTaggedNodeCodec.1]
  rw [(exact_MatrixNumericRows matrixShiftBound amount cutoff).boundField,
    exact_MatrixBoundShiftValue]
  rfl

mutual
private theorem termCorrect (amount : Nat) :
    ∀ (q : NTerm) (cutoff : Nat),
      matrixTermValue matrixShiftBound amount cutoff (encodeTerm q) =
        encodeTerm (shift amount cutoff q)
  | .free ty i,cutoff => by
      simpa only [shift,encodeTerm,exact_ExactTaggedNodeCodec.1] using
        (exact_MatrixNumericRows matrixShiftBound amount cutoff).free (encodeTy ty) i
  | .bound ty i,cutoff => boundValue amount cutoff ty i
  | .lam ty body,cutoff => by
      simp only [shift,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows matrixShiftBound amount cutoff).lambda,
        termCorrect amount body (cutoff+1)]
  | .bottom ty,cutoff => by
      simpa only [shift,encodeTerm,exact_ExactTaggedNodeCodec.1] using
        (exact_MatrixNumericRows matrixShiftBound amount cutoff).bottom (encodeTy ty)
  | .ordinary head args,cutoff => by
      simp only [shift,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows matrixShiftBound amount cutoff).ordinary,
        argsCorrect amount args cutoff]
  | .numbered head ty key left right,cutoff => by
      simp only [shift,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows matrixShiftBound amount cutoff).numbered,
        argsCorrect amount left cutoff,argsCorrect amount right cutoff]
  | .auxApp dom cod fn arg,cutoff => by
      simp only [shift,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows matrixShiftBound amount cutoff).auxiliary,
        termCorrect amount fn cutoff,termCorrect amount arg cutoff]

private theorem argsCorrect (amount : Nat) :
    ∀ (qs : NArgs) (cutoff : Nat),
      matrixArgsValue matrixShiftBound amount cutoff (encodeArgs qs) =
        encodeArgs (shiftArgs amount cutoff qs)
  | .nil,cutoff => (exact_MatrixNumericRows matrixShiftBound amount cutoff).argsNil
  | .cons head tail,cutoff => by
      simp only [shiftArgs,encodeArgs]
      change matrixArgsValue matrixShiftBound amount cutoff
        (NumberedWindowPairAlgorithm.pair (encodeTerm head) (encodeArgs tail)+1) = _
      rw [(exact_MatrixNumericRows matrixShiftBound amount cutoff).argsCons,
        termCorrect amount head cutoff,argsCorrect amount tail cutoff]
      rfl
end

private theorem unaryAt {m : Nat} (p : Program 1) (q : Program m) (xs : List.Vector Nat m) :
    evaluate (.composition p (fun _ : Fin 1 => q)) xs = run p (evaluate q xs) := by
  unfold run
  rw [evaluate,vectorOne]

private theorem projected (amount cutoff raw : Nat) :
    evaluate matrixShiftValue (amount ::ᵥ cutoff ::ᵥ raw ::ᵥ nil) =
      matrixTermValue matrixShiftBound amount cutoff raw + 1 := by
  rw [matrixShiftValue,singletonMatrixValue,unaryAt,unaryAt]
  rfl

/-- The physical shared matrix realizes the original shift for every
input, including the designated successor report when syntax fails. -/
theorem exact_MatrixShiftFits : MatrixShiftFits := by
  intro V fit
  have allInputs : ∀ amount cutoff raw : Nat,
      evaluate (matrixShift V) (amount ::ᵥ cutoff ::ᵥ raw ::ᵥ nil) =
        ((NumberedWindowShiftAlgorithm.output amount cutoff raw).1).getD 0 + 1 := by
    intro amount cutoff raw
    let xs := amount ::ᵥ cutoff ::ᵥ raw ::ᵥ nil
    change evaluate (matrixShift V) xs = _
    have checked : evaluate (NumberedWindowInternalSparseRawFunctionFrame.onRaw V 2) xs =
        (decodeTerm raw).isSome.toNat := by
      rw [atSlot]
      change evaluate V (raw ::ᵥ nil) = _
      rw [fit,exact_ExactTermArgsGuards]
      rfl
    cases report : decodeTerm raw with
    | none =>
        rw [matrixShift,evalBranch,checked,exact_ShiftOutput,report]
        exact oneEvaluation xs
    | some body =>
        rw [matrixShift,evalBranch,checked,exact_ShiftOutput,report]
        change evaluate matrixShiftValue xs = encodeTerm (shift amount cutoff body) + 1
        rw [projected]
        have result := termCorrect amount body cutoff
        rw [(exact_TermCodec.1 raw body).mp report] at result
        rw [result]
  refine ⟨allInputs,?_⟩
  intro arg depth
  rw [matrixShiftHit,evaluate,vectorThree]
  change evaluate (matrixShift V)
    (depth ::ᵥ evaluate (InternalAcceptance.constantZero 2) (arg ::ᵥ depth ::ᵥ nil) ::ᵥ arg ::ᵥ nil) =
    shiftHitValue arg depth
  rw [zeroEvaluation]
  exact allInputs depth 0 arg

#print axioms exact_MatrixShiftFits

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftFitProofV2
