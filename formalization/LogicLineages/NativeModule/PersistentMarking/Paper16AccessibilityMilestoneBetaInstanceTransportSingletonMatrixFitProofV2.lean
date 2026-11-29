module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticSingletonChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundCalibrationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonAtomsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixFitProofV2

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalAcceptance (constantZero)
open InternalApplicationValidityStackEvaluationProof (zeroEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne)
open NumberedWindowSyntax (NTerm NArgs substitute substituteArgs)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs decodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowAtomicRawStepFieldProof (nodePacked)
open NumberedWindowArithmeticSingletonChecks (exact_ExactSingletonOutput)
open NumberedWindowArithmeticSyntaxAlgorithmChecks (exact_ExactTermArgsGuards)
open NumberedWindowArithmeticSyntaxAlgorithmTargets (OriginalRow)
open NumberedWindowSingletonAlgorithm (output)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowInternalLiteralSingletonDepthNumericProof (depthInstanceValue)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (ShiftHitFit boundInstance)
open NumberedWindowInternalLiteralSingletonBoundCalibrationProof (exact_LiteralBoundInstance)
open NumberedWindowInternalLiteralSingletonAtomsNumericProof (exact_LiteralSingletonSyntaxBit)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsProofV2 (exact_MatrixNumericRows)

private theorem syntaxOf (q : NTerm) : (syntaxBits (encodeTerm q)).1 = true := by
  rw [exact_ExactTermArgsGuards]
  change (decodeTerm (encodeTerm q)).isSome = true
  rw [exact_TermCodec.2.1]
  rfl

private theorem encodedValue (a q : NTerm) (depth : Nat) :
    depthInstanceValue (encodeTerm a) depth (encodeTerm q) =
      encodeTerm (substitute (.cons a .nil) depth q) + 1 := by
  unfold depthInstanceValue
  rw [exact_ExactSingletonOutput,exact_TermCodec.2.1,exact_TermCodec.2.1]
  rfl

private theorem boundValue (H : Program 2) (hFit : ShiftHitFit H) (a : NTerm) (depth : Nat)
    (ty : Ty) (i : Nat) :
    matrixTermValue (boundInstance H) (encodeTerm a) depth (encodeTerm (.bound ty i)) =
      encodeTerm (substitute (.cons a .nil) depth (.bound ty i)) := by
  let q : NTerm := .bound ty i
  have node : unpackNode (encodeTerm q) = some (1,[encodeTy ty,i]) := by
    simpa only [q,encodeTerm,exact_ExactTaggedNodeCodec.1] using nodePacked 1 [encodeTy ty,i]
  have emitted := exact_LiteralBoundInstance H hFit (encodeTerm a) depth (encodeTerm q)
    (encodeTy ty) i (syntaxOf a) (syntaxOf q) node
  have row := (exact_MatrixNumericRows (boundInstance H) (encodeTerm a) depth).boundField (encodeTy ty) i
  change matrixTermValue (boundInstance H) (encodeTerm a) depth (encodeTerm q) = _
  have equation :
      matrixTermValue (boundInstance H) (encodeTerm a) depth (encodeTerm q) =
        (evaluate (boundInstance H) (encodeTerm a ::ᵥ depth ::ᵥ encodeTerm q ::ᵥ nil)).pred := by
    simpa only [q,encodeTerm,exact_ExactTaggedNodeCodec.1] using row
  rw [equation,emitted,encodedValue]
  rfl

mutual
private theorem termCorrect (H : Program 2) (fit : ShiftHitFit H) (a : NTerm) :
    ∀ (q : NTerm) (depth : Nat),
      matrixTermValue (boundInstance H) (encodeTerm a) depth (encodeTerm q) =
        encodeTerm (substitute (.cons a .nil) depth q)
  | .free ty i,depth => by
      simpa only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1] using
        (exact_MatrixNumericRows (boundInstance H) (encodeTerm a) depth).free (encodeTy ty) i
  | .bound ty i,depth => boundValue H fit a depth ty i
  | .lam ty body,depth => by
      simp only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows (boundInstance H) (encodeTerm a) depth).lambda,
        termCorrect H fit a body (depth+1)]
  | .bottom ty,depth => by
      simpa only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1] using
        (exact_MatrixNumericRows (boundInstance H) (encodeTerm a) depth).bottom (encodeTy ty)
  | .ordinary head args,depth => by
      simp only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows (boundInstance H) (encodeTerm a) depth).ordinary,
        argsCorrect H fit a args depth]
  | .numbered head ty key left right,depth => by
      simp only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows (boundInstance H) (encodeTerm a) depth).numbered,
        argsCorrect H fit a left depth,argsCorrect H fit a right depth]
  | .auxApp dom cod fn arg,depth => by
      simp only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows (boundInstance H) (encodeTerm a) depth).auxiliary,
        termCorrect H fit a fn depth,termCorrect H fit a arg depth]

private theorem argsCorrect (H : Program 2) (fit : ShiftHitFit H) (a : NTerm) :
    ∀ (qs : NArgs) (depth : Nat),
      matrixArgsValue (boundInstance H) (encodeTerm a) depth (encodeArgs qs) =
        encodeArgs (substituteArgs (.cons a .nil) depth qs)
  | .nil,depth => (exact_MatrixNumericRows (boundInstance H) (encodeTerm a) depth).argsNil
  | .cons head tail,depth => by
      simp only [substituteArgs,encodeArgs]
      change matrixArgsValue (boundInstance H) (encodeTerm a) depth
        (NumberedWindowPairAlgorithm.pair (encodeTerm head) (encodeArgs tail)+1) = _
      rw [(exact_MatrixNumericRows (boundInstance H) (encodeTerm a) depth).argsCons,
        termCorrect H fit a head depth,argsCorrect H fit a tail depth]
      rfl
end

private theorem unaryAt {m : Nat} (p : Program 1) (q : Program m) (tape : List.Vector Nat m) :
    evaluate (.composition p (fun _ : Fin 1 => q)) tape = run p (evaluate q tape) := by
  unfold run
  rw [evaluate,vectorOne]

private theorem projected (bound : Program 3) (input depth raw : Nat) :
    evaluate (singletonMatrixValue bound) (input ::ᵥ depth ::ᵥ raw ::ᵥ nil) =
      matrixTermValue bound input depth raw + 1 := by
  rw [singletonMatrixValue,unaryAt,unaryAt]
  rfl

/-- The actual recursive physical program agrees at all depths with
the original singleton on every arithmetic input, including failures
of either original syntax check. -/
theorem exact_ConcreteSingletonMatrixFit : ConcreteSingletonMatrixFit := by
  intro V H fitted shifted a depth q
  let tape := a ::ᵥ depth ::ᵥ q ::ᵥ nil
  change evaluate (singletonMatrixSeed V H) tape = depthInstanceValue a depth q
  cases da : decodeTerm a <;> cases dq : decodeTerm q
  all_goals
    rw [singletonMatrixSeed,evalBranch,exact_LiteralSingletonSyntaxBit V fitted]
    rw [exact_ExactTermArgsGuards a,exact_ExactTermArgsGuards q]
    simp only [OriginalRow]
    unfold depthInstanceValue
    rw [exact_ExactSingletonOutput]
  · simp [da,dq,zeroEvaluation]
  · simp [da,dq,zeroEvaluation]
  · simp [da,dq,zeroEvaluation]
  · rename_i original body
    simp only [da,dq,Option.isSome_some,Bool.true_and,Bool.toNat_true,
      Nat.one_ne_zero,if_false,Option.bind_some,Option.map_some,Option.getD_some]
    rw [projected]
    have result := termCorrect H shifted original body depth
    rw [(exact_TermCodec.1 a original).mp da,(exact_TermCodec.1 q body).mp dq] at result
    rw [result]

#print axioms exact_ConcreteSingletonMatrixFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixFitProofV2
