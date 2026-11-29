module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof

/-! Frozen target 19929361adace3df38779c8f7dde533652c1452ba9fd29688721d1bed3329787. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalQuotientComparisonProof (equalToNext zeroLessSuccessor)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenSparseConsWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1 (wrappedFuelBaseWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsTargetsV1

theorem exact_OpenRootWitnessWeak : OpenRootWitnessWeak := by
  intro B α Γ a b bounded
  have zero : D B Γ (ltF (z : OTerm α) (suc z)) := ⟨equalToNext (refl z)⟩
  have tail := exact_OpenSparseConsWeak B α Γ a b z z bounded zero
  simpa only [rootWitnessTerm] using exact_OpenSparseConsWeak B α Γ z z
    (rawCons a z) (rawCons b z) zero tail

theorem exact_OpenMarkWitnessWeak : OpenMarkWitnessWeak := by
  intro B α Γ a b bounded
  have zero : D B Γ (ltF (z : OTerm α) (suc z)) := ⟨equalToNext (refl z)⟩
  have tail := exact_OpenSparseConsWeak B α Γ a b z z bounded zero
  have body : D B Γ (ltF (markPayload a) (suc (markPayload b))) := by
    simpa only [markPayload,packedBody] using exact_OpenSparseConsWeak B α Γ z z
      (rawCons a z) (rawCons b z) zero tail
  exact exact_OpenRootWitnessWeak B α Γ (markPayload a) (markPayload b) body

theorem exact_OpenLowerWitnessFuelBase : OpenLowerWitnessFuelBase := by
  intro B α Γ cap
  have literal : D B Γ (ltF lowerPayload (markPayload (suc (z : OTerm α)))) := by
    simpa only [lowerPayload,markPayload,packedBody] using
      (exact_OpenRawConsBounds B α Γ z (rawCons (suc z) z)).2
  have first := exact_OpenRootWitnessWeak B α Γ lowerPayload (markPayload (suc z))
    (rightSuccessor _ _ literal)
  have last := wrappedFuelBaseWeak (B := B) (Γ := Γ) z cap ⟨zeroLessSuccessor cap⟩
  exact weakTrans (rootWitnessTerm lowerPayload) (rootWitnessTerm (markPayload (suc z)))
    (rootWitnessTerm (markPayload (suc cap))) first last

theorem exact_OpenMarkWitnessFuelBase : OpenMarkWitnessFuelBase := by
  intro B α Γ stamp cap bounded
  exact exact_OpenMarkWitnessWeak B α Γ stamp (suc cap) bounded
#print axioms exact_OpenRootWitnessWeak
#print axioms exact_OpenMarkWitnessWeak
#print axioms exact_OpenLowerWitnessFuelBase
#print axioms exact_OpenMarkWitnessFuelBase
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsProofV1
