module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Congruence of the actual sparse node constructor, by its field-list cons coding.
Frozen target SHA-256 `0820accefc5f062013266d325e928585bb9ab431d0113d146a512aeb153a83b7`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_SparseConsCongruence)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

theorem exact_PackedEndpointCongruence : PackedEndpointCongruence := by
  intro B α Γ tag fs gs equal
  have body : D B Γ (eqn (packedBody fs) (packedBody gs)) := by
    induction equal with
    | nil => exact ⟨refl z⟩
    | @cons h k ts us e _ ih =>
      exact exact_SparseConsCongruence B α Γ h k (packedBody ts) (packedBody us) e ih
  exact exact_SparseConsCongruence B α Γ (numeral tag) (numeral tag) (packedBody fs) (packedBody gs)
    ⟨refl (numeral tag)⟩ body

#print axioms exact_PackedEndpointCongruence

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
