module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectSlotScalarTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackDestinationScalarProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

/-! Frozen target SHA-256 cd7819cd8af23127f24ebdca805313056787f0fac28e0f8d563e5ae4ca12d3f5. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectSlotScalarProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalQuotientComparisonProof (orLeft orRight)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership literalChoices)
open NumberedWindowInternalLiteralTypeMembershipSupportProof (choicesToMember)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportFilteredLeastProofV1 (exact_FilteredLeastProjection)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorCoordinatesChildProofV1 (exact_ConstructorChildAddressCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastProofV1 (exact_GuardedChildLeastRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackDestinationScalarProofV1 (exact_ScalarAtImageLeast)
open Paper16AccessibilityMilestoneWrappedJoinedSelectSlotScalarTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem literalCodeInWindow (codes : List Nat) (tag : Nat) (listed : tag ∈ codes) :
    D B Γ (literalMembership codes (numeral tag)) := by
  apply choicesToMember codes (numeral tag)
  induction codes with
  | nil => simp at listed
  | cons head tail ih =>
    obtain same | rest := List.mem_cons.mp listed
    · subst head
      exact ⟨orLeft (refl _)⟩
    · exact (ih rest).map orRight

theorem exact_OpenTypedPositiveSlotScalar : OpenTypedPositiveSlotScalar := by
  intro s cv tv C Q Base codes E L i child ends stable reports typeOK B α Γ ctx raw value context active
  let goal := programGraph i (suc z) ![suc value]
  apply exact_ConstructorChildAddressCases (guardedChildLeast Q L) codes B α Γ ctx raw value goal active
  intro β j Δ ty k tagged keep selected address
  let c := ctx.relabel j
  let n := raw.relabel j
  let t : OTerm β := numeral ty
  have ctxOK := renameInto context j Δ keep
  change D B Δ ((NumberedWindowInternalSparsePathEnvelopeTargets.unary cv (suc z) ctx).relabel j) at ctxOK
  simp only [unaryRename,sucRelabel,zRelabel] at ctxOK
  obtain ⟨window,least⟩ := (exact_GuardedChildLeastRows Q L B β Δ ![c,t,n] k).mp selected
  have member : D B Δ (literalMembership codes t) := literalCodeInWindow codes ty tagged
  have ranked := typeOK B β Δ t member
  obtain ⟨scalar,_,_⟩ := exact_ScalarAtImageLeast s cv tv C Q Base codes ends stable reports
    B β Δ c t n k ctxOK ranked member window
    (exact_FilteredLeastProjection C Base s B β Δ c t n k least)
  change D B Δ ((NumberedWindowInternalSparsePathEnvelopeTargets.unary i (suc z) (suc value)).relabel j)
  simp only [unaryRename,sucRelabel,zRelabel]
  exact inputsTransport i (suc z) ![addressTerm c t k] ![suc (value.relabel j)]
    (fun slot => by obtain rfl := Fin.eq_zero slot; exact address.map symm) scalar

#print axioms exact_OpenTypedPositiveSlotScalar

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectSlotScalarProofV1
