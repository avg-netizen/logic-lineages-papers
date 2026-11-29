module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRankNumericProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSourceBagProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowNumberedDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowPreservationGuardProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowTypingBitsArgsProof

/-! The installed programs read the whole original constructor profile. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open NumberedWindowApplicationDomainProof (annotation)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticHeadCode (encodeHead)
open NumberedWindowArithmeticTermCode (encodeTerm encodeArgs)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowDomain (InWindow BaseTyped)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowNumberedDomainProof (ArgsGuard parts)
open NumberedWindowPreservationGuardProof (ordinaryParts consParts)
open NumberedWindowSyntax (NTerm NArgs)
open NumberedWindowTypingBitsArgsProof (extrasBase)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
  (exact_PackedOrdinaryCoordinates exact_PackedNumberedCoordinates)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesRankNumericProofV2 (exact_PackedHeadRank)
open Paper16AccessibilityMilestoneConstructorCoordinatesSourceBagProofV1 (exact_ConstructorBagRepresentsSlots)

private theorem allTypedSlots {S K C} (qs : NArgs) {types : List Ty}
    (typed : BaseTyped C qs types) (guard : ArgsGuard S K qs) :
    ∀ q ∈ qs.toList, InWindow S K C q.type q := by
  cases qs with
  | nil => intro q accepted; cases accepted
  | cons q qs =>
    cases typed with
    | cons hq hs =>
      obtain ⟨g,gs⟩ := consParts guard
      intro child included
      have known : child ∈ q :: qs.toList := included
      rcases List.mem_cons.mp known with rfl | found
      · exact ⟨(annotation hq).symm ▸ hq,g⟩
      · exact allTypedSlots qs hs gs child found
termination_by structural qs

theorem exact_OrdinarySourceProfile : OrdinarySourceProfile := by
  intro S K Γ i W L f bs closed scalarFit windowFit leastFit h
  obtain ⟨base,head,baseGuard⟩ := ordinaryParts h
  let c := pack (Γ.map encodeTy)
  let x := sourceAddress Γ f.result (.ordinary f bs)
  have coordinates := exact_PackedOrdinaryCoordinates c (encodeTy f.result) (encodeHead f) (encodeArgs bs)
  simp only [← exact_ExactTaggedNodeCodec.1] at coordinates
  obtain ⟨context,read,ordinary,numbered,baseField,extraField⟩ := coordinates
  have baseBags := exact_ConstructorBagRepresentsSlots S K Γ bs false i W L x
    closed (allTypedSlots bs base baseGuard) scalarFit windowFit leastFit context baseField
  have noSlots : ∀ q ∈ (NArgs.nil).toList, InWindow S K
      (NumberedWindowArithmeticLeastClass.finiteC Γ) q.type q := by
    intro q included
    cases included
  have extras := exact_ConstructorBagRepresentsSlots S K Γ .nil true i W L x
    closed noSlots scalarFit windowFit leastFit context extraField
  exact ⟨exact_PackedHeadRank S K f x head read,⟨ordinary,numbered⟩,baseBags,extras⟩

theorem exact_NumberedSourceProfile : NumberedSourceProfile := by
  intro S K Γ i W L f τ k bs es closed scalarFit windowFit leastFit h
  obtain ⟨base,extra,head,baseGuard,extraGuard⟩ := parts h
  let c := pack (Γ.map encodeTy)
  let x := sourceAddress Γ τ (.numbered f τ k bs es)
  have coordinates := exact_PackedNumberedCoordinates c (encodeTy τ) (encodeHead f) k (encodeArgs bs) (encodeArgs es)
  simp only [← exact_ExactTaggedNodeCodec.1] at coordinates
  obtain ⟨context,read,ordinary,numbered,label,baseField,extraField⟩ := coordinates
  have baseBags := exact_ConstructorBagRepresentsSlots S K Γ bs false i W L x
    closed (allTypedSlots bs base baseGuard) scalarFit windowFit leastFit context baseField
  have extras := exact_ConstructorBagRepresentsSlots S K Γ es true i W L x
    closed (allTypedSlots es (extrasBase extra) extraGuard) scalarFit windowFit leastFit context extraField
  exact ⟨exact_PackedHeadRank S K f x head read,⟨ordinary,numbered,label⟩,baseBags,extras⟩

#print axioms exact_OrdinarySourceProfile
#print axioms exact_NumberedSourceProfile

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileProofV1
