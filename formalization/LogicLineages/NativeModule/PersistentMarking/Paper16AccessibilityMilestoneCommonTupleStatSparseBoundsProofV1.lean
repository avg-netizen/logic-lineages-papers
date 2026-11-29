module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof

/-! Frozen target9ef1a9d0fba86e65734f49bb34348f497846ecd5a14c21ac8e568b134db71043. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalSquareRootArithmetic (square)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (addWeakBoth squareWeak)
open ID1Completion.InternalPairingSumBoundsArithmeticProof (successorWeak)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsTargetsV1

theorem exact_OpenSparsePairWeak : OpenSparsePairWeak := by
  intro B α Γ a A b C first last
  have sum := addWeakBoth a A b C first last
  have squared := squareWeak (add a b) (add A C) sum
  have result := addWeakBoth (square (add a b)) (square (add A C)) a A squared first
  simpa only [pairTerm,square,add] using result

theorem exact_OpenSparseConsWeak : OpenSparseConsWeak := by
  intro B α Γ a A b C first last
  have bounded := exact_OpenSparsePairWeak B α Γ a A b C first last
  simpa only [rawCons, ID1Completion.InternalPairingSumBounds.weakBound,
    ID1Completion.InternalLessThan.strictLess] using
    successorWeak (pairTerm a b) (pairTerm A C) bounded

theorem exact_OpenPackedBodyWeak : OpenPackedBodyWeak := by
  intro B α Γ xs ys bounded
  induction bounded with
  | nil => exact ⟨equalToNext (refl z)⟩
  | @cons a b xs ys first rest ih =>
    exact exact_OpenSparseConsWeak B α Γ a b (packedBody xs) (packedBody ys) first ih

theorem exact_OpenPackedNodeWeak : OpenPackedNodeWeak := by
  intro tag B α Γ xs ys bounded
  have self : D B Γ (ltF (numeral tag : OTerm α) (suc (numeral tag))) :=
    ⟨equalToNext (refl _)⟩
  exact exact_OpenSparseConsWeak B α Γ (numeral tag) (numeral tag) (packedBody xs) (packedBody ys)
    self (exact_OpenPackedBodyWeak B α Γ xs ys bounded)
#print axioms exact_OpenSparsePairWeak
#print axioms exact_OpenSparseConsWeak
#print axioms exact_OpenPackedBodyWeak
#print axioms exact_OpenPackedNodeWeak
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
