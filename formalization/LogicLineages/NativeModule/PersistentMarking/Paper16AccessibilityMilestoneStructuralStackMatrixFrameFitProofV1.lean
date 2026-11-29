module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameFitTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixDecodedProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameProofV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundRowsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaLexicalGateNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOrderedMinimumNumericStepProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

/-! Calibration of the open stack's zero-depth term and cursor programs.
Frozen target SHA-256 `79812d7ff51ddb0778047a991b46c853b7c8f059e64b1fdbf5d0c13637fe695a`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameFitProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open NumberedWindowSyntax (NTerm NArgs substitute)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowFieldAlgorithm (packNode)
open NumberedWindowAtomicRawStepFieldProof (nodePacked)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalTernaryComposition)
open NumberedWindowInternalSparseOrderedMinimumNumericStepProof (unaryValue)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundShape)
open NumberedWindowInternalLiteralSingletonBoundRowsNumericProof
  (exact_LiteralBoundShapeBit exact_LiteralBoundShape)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (seedInput)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed cursorBoundSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2
  (stackMatrixBound stackMatrixStage stackBoundZero)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed stackMatrixRaw)
open Paper16AccessibilityMilestoneStructuralStackMatrixDecodedProofV2 (exact_DecodedMatrixSubstitution)
open Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameTargetsV2 (encodedFrameEntries)
open Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameProofV2 (exact_ActualStackMatrixEncodedBoundFit)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameFitTargetsV1

theorem exact_EncodedMatrixFrameFit : EncodedMatrixFrameFit := by
  intro H fit dst values q
  let entries := encodedFrameEntries dst values
  let raw := encodeTerm q
  let full := entries ::ᵥ 0 ::ᵥ raw ::ᵥ nil
  have bound := exact_ActualStackMatrixEncodedBoundFit H fit dst values
  have computed := (exact_DecodedMatrixSubstitution (stackMatrixBound H) entries values bound).1 q 0
  have succeeded : evaluate (stackMatrixRaw H) full + 1 = encodeTerm (substitute values 0 q) + 1 := by
    change evaluate (singletonMatrixValue (stackMatrixBound H)) full = _ at computed
    rw [singletonMatrixValue,unaryValue] at computed
    exact computed
  change evaluate (stackMatrixFrameSeed H) (entries ::ᵥ raw ::ᵥ nil) = _
  rw [stackMatrixFrameSeed,evalTernaryComposition]
  exact Nat.add_right_cancel succeeded

private theorem pickedShape (entries raw : Nat) :
    evaluate (seedInput boundShape 1) (entries ::ᵥ raw ::ᵥ nil) = run boundShape raw := by
  unfold seedInput run
  rw [unaryValue]
  rfl

private theorem offBound (tag : Nat) (fields : List Nat) (other : tag ≠ 1) :
    run boundShape (packNode tag fields) = 0 := by
  rcases exact_LiteralBoundShapeBit (packNode tag fields) with no | yes
  · exact no
  · obtain ⟨ty,i,seen⟩ := (exact_LiteralBoundShape _).mp yes
    rw [nodePacked] at seen
    exact False.elim (other (congrArg Prod.fst (Option.some.inj seen)))

private theorem nonboundShape (q : NTerm) (other : ∀ ty i, q ≠ .bound ty i) :
    run boundShape (encodeTerm q) = 0 := by
  cases q with
  | bound ty i => exact False.elim (other ty i rfl)
  | free ty x => rw [encodeTerm,exact_ExactTaggedNodeCodec.1]; exact offBound _ _ (by decide)
  | lam ty body => rw [encodeTerm,exact_ExactTaggedNodeCodec.1]; exact offBound _ _ (by decide)
  | bottom ty => rw [encodeTerm,exact_ExactTaggedNodeCodec.1]; exact offBound _ _ (by decide)
  | ordinary head args => rw [encodeTerm,exact_ExactTaggedNodeCodec.1]; exact offBound _ _ (by decide)
  | numbered head ty label base extras => rw [encodeTerm,exact_ExactTaggedNodeCodec.1]; exact offBound _ _ (by decide)
  | auxApp dom cod fn arg => rw [encodeTerm,exact_ExactTaggedNodeCodec.1]; exact offBound _ _ (by decide)

theorem exact_EncodedMatrixCursorFit : EncodedMatrixCursorFit := by
  intro H fit dst values q
  let entries := encodedFrameEntries dst values
  let raw := encodeTerm q
  have tape : evaluate (seedInput boundShape 1) (entries ::ᵥ raw ::ᵥ nil) = run boundShape raw :=
    pickedShape entries raw
  change evaluate (cursorSeed (stackMatrixFrameSeed H)) (entries ::ᵥ raw ::ᵥ nil) = _
  rw [cursorSeed,evalBranch,tape]
  by_cases bound : ∃ ty i, q = .bound ty i
  · obtain ⟨ty,i,rfl⟩ := bound
    have yes : run boundShape raw = 1 := by
      apply (exact_LiteralBoundShape raw).mpr
      unfold raw
      rw [encodeTerm,exact_ExactTaggedNodeCodec.1,nodePacked]
      exact ⟨_,_,rfl⟩
    rw [yes,if_neg Nat.one_ne_zero]
    have hit := exact_ActualStackMatrixEncodedBoundFit H fit dst values 0 ty i
    change evaluate (stackMatrixBound H) (entries ::ᵥ 0 ::ᵥ raw ::ᵥ nil) = _ at hit
    rw [stackMatrixBound,evalBranch] at hit
    have control : evaluate (.projection 1) (entries ::ᵥ 0 ::ᵥ raw ::ᵥ nil) = 0 := rfl
    rw [control,if_pos rfl,stackBoundZero,callOne,unaryValue] at hit
    have normalized : evaluate cursorBoundSeed (entries ::ᵥ raw ::ᵥ nil) + 1 =
        encodeTerm (substitute values 0 (.bound ty i)) + 1 := hit
    exact Nat.add_right_cancel normalized
  · have no : run boundShape raw = 0 := nonboundShape q (fun ty i eq => bound ⟨ty,i,eq⟩)
    rw [no,if_pos rfl]
    exact exact_EncodedMatrixFrameFit H fit dst values q

#print axioms exact_EncodedMatrixFrameFit
#print axioms exact_EncodedMatrixCursorFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameFitProofV1
