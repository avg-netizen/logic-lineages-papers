module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGateProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveHeadDecompositionChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveHeadDecompositionFinishProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveHeadDecompositionWitnessProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen target SHA-256 9827cead0802b37685740e76e6511adb627fee2a2237cae7bf913af317eecc80. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPositivePrependProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (equalEqn)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc hopCodeTerm hopCertified rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenChecks (exact_OpenHopEnvelope)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGateProof (acceptCalls)
open NumberedWindowInternalSparsePositiveHeadDecompositionTargets (headData)
open NumberedWindowInternalSparsePositiveHeadDecompositionFinishProof (fromPositive)
open NumberedWindowInternalSparsePositiveHeadDecompositionWitnessProof (provideHead)
open NumberedWindowInternalSparsePositiveHeadDecompositionChecks (exact_OpenPositiveHeadDecomposition)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV1 (OpenStatPositivePrependLiteral)

theorem exact_OpenStatPositivePrependLiteral : OpenStatPositivePrependLiteral := by
  intro raw L B α Γ ctx ty src mid dst q w r tail calls rest
  let head := hopCodeTerm mid q w r
  let cert := rawCons head tail
  obtain ⟨hopLaw⟩ := exact_OpenHopEnvelope B α head mid q w r
  have logical : D B Γ (equal head (hopCodeTerm mid q w r)) := by
    rw [equalEqn]
    exact ⟨refl head⟩
  obtain ⟨hop⟩ := (show D B Γ (hopCertified head mid q w r) from
    closedApply ⟨Derivation.conjunctionLeft hopLaw⟩ logical)
  obtain ⟨given⟩ := calls
  obtain ⟨next⟩ := acceptCalls raw L ctx ty src head mid q w r
    ⟨Derivation.conjunctionIntroduction hop given⟩
  obtain ⟨cell⟩ := NumberedWindowInternalSparsePairGraphProof.consGraph (body := B) (Γ := Γ) head tail
  obtain ⟨done⟩ := fromPositive raw L ctx ty mid tail dst rest
  have row : D B Γ (headData raw L ctx ty src cert dst head tail mid) :=
    ⟨Derivation.conjunctionIntroduction cell
      (Derivation.conjunctionIntroduction next (Derivation.conjunctionRight done))⟩
  have supplied := provideHead raw L ctx ty src cert dst head tail mid row
  obtain ⟨fold⟩ := exact_OpenPositiveHeadDecomposition B raw L α ctx ty src cert dst
  exact closedApply ⟨Derivation.conjunctionRight fold⟩ supplied

#print axioms exact_OpenStatPositivePrependLiteral

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPositivePrependProofV1
