module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixDecodedTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOrderedMinimumNumericStepProof

/-! The decoded simultaneous computation uses the same physical rows.
Frozen target SHA-256 `23e4a9942e670f30722ff836746469cc42b658d75c1f0db2e1e4002b061d822f`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixDecodedProofV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowSyntax (NTerm NArgs substitute substituteArgs)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowActualPairAlgorithmChecks (currentPair)
open NumberedWindowFieldAlgorithm (packNode)
open NumberedWindowInternalSparseOrderedMinimumNumericStepProof (unaryValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericTargetsV1 (matrixTermValue matrixArgsValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRowsProofV2 (exact_MatrixNumericRows)
open Paper16AccessibilityMilestoneStructuralStackMatrixDecodedTargetsV2

private theorem boundValue (bound : Program 3) (input : Nat) (values : NArgs)
    (fit : MatrixEncodedBoundFit bound input values) (depth : Nat) (ty : Ty) (i : Nat) :
    matrixTermValue bound input depth (encodeTerm (.bound ty i)) =
      encodeTerm (substitute values depth (.bound ty i)) := by
  have code : encodeTerm (.bound ty i) = packNode 1 [encodeTy ty,i] := by
    simp only [encodeTerm,exact_ExactTaggedNodeCodec.1]
  have hit := fit depth ty i
  rw [code] at hit ⊢
  rw [(exact_MatrixNumericRows bound input depth).boundField,hit]
  rfl

mutual
private theorem termCorrect (bound : Program 3) (input : Nat) (values : NArgs)
    (fit : MatrixEncodedBoundFit bound input values) :
    ∀ (q : NTerm) (depth : Nat),
      matrixTermValue bound input depth (encodeTerm q) = encodeTerm (substitute values depth q)
  | .free ty i,depth => by
      simpa only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1] using
        (exact_MatrixNumericRows bound input depth).free (encodeTy ty) i
  | .bound ty i,depth => boundValue bound input values fit depth ty i
  | .lam ty body,depth => by
      simp only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows bound input depth).lambda,
        termCorrect bound input values fit body (depth+1)]
  | .bottom ty,depth => by
      simpa only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1] using
        (exact_MatrixNumericRows bound input depth).bottom (encodeTy ty)
  | .ordinary head args,depth => by
      simp only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows bound input depth).ordinary,
        argsCorrect bound input values fit args depth]
  | .numbered head ty key left right,depth => by
      simp only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows bound input depth).numbered,
        argsCorrect bound input values fit left depth,argsCorrect bound input values fit right depth]
  | .auxApp dom cod fn arg,depth => by
      simp only [substitute,encodeTerm,exact_ExactTaggedNodeCodec.1]
      rw [(exact_MatrixNumericRows bound input depth).auxiliary,
        termCorrect bound input values fit fn depth,termCorrect bound input values fit arg depth]

private theorem argsCorrect (bound : Program 3) (input : Nat) (values : NArgs)
    (fit : MatrixEncodedBoundFit bound input values) :
    ∀ (qs : NArgs) (depth : Nat),
      matrixArgsValue bound input depth (encodeArgs qs) = encodeArgs (substituteArgs values depth qs)
  | .nil,depth => (exact_MatrixNumericRows bound input depth).argsNil
  | .cons head tail,depth => by
      simp only [substituteArgs,encodeArgs]
      change matrixArgsValue bound input depth
        (NumberedWindowPairAlgorithm.pair (encodeTerm head) (encodeArgs tail)+1) = _
      rw [(exact_MatrixNumericRows bound input depth).argsCons,
        termCorrect bound input values fit head depth,argsCorrect bound input values fit tail depth,
        currentPair]
end

private theorem termProjection (bound : Program 3) (input depth raw : Nat) :
    evaluate (singletonMatrixValue bound) (input ::ᵥ depth ::ᵥ raw ::ᵥ nil) =
      matrixTermValue bound input depth raw + 1 := by
  rw [singletonMatrixValue,unaryValue,unaryValue]
  rfl

theorem exact_DecodedMatrixSubstitution : DecodedMatrixSubstitution := by
  intro bound input values fit
  refine ⟨?_,argsCorrect bound input values fit⟩
  intro q depth
  rw [termProjection,termCorrect bound input values fit q depth]

#print axioms exact_DecodedMatrixSubstitution

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixDecodedProofV2

