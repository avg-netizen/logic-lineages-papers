module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1

/-! Frozen target 5041f0b8a78b06200cc07f575c1a2c480d8fa973c7729a9b204be24b6d5126ab. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalFreshProbeEmitterObjectTargets (consTerm)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenPackedNodeWeak)
open Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsTargetsV1

theorem exact_OpenStatAddressCapBound : OpenStatAddressCapBound := by
  intro B α Γ ctx ty raw cap typeCap types rawCode
  have fields : List.Forall₂ (fun a b => D B Γ (ltF a (suc b))) [ctx,ty,raw] [ctx,typeCap,cap] :=
    .cons ⟨equalToNext (refl ctx)⟩ (.cons types (.cons rawCode .nil))
  have result := exact_OpenPackedNodeWeak 3 B α Γ _ _ fields
  simpa only [addressCapTerm,addressTerm,consTerm,packedBody,rawCons] using result

theorem exact_OpenStatInsertedCapBound : OpenStatInsertedCapBound := by
  intro B α Γ ctx cap typeCap path target owner cert first middle last
  have fields : List.Forall₂ (fun a b => D B Γ (ltF a (suc b)))
      [target,owner,cert] [addressCapTerm cap ctx typeCap,addressCapTerm cap ctx typeCap,path] :=
    .cons first (.cons middle (.cons last .nil))
  have result := exact_OpenPackedNodeWeak 4 B α Γ _ _ fields
  simpa only [insertionCapTerm,tripleTerm,packedBody,rawCons] using result

theorem exact_OpenStatDirectCapBound : OpenStatDirectCapBound := by
  intro B α Γ kept removed inserted keys rows first middle last
  have fields : List.Forall₂ (fun a b => D B Γ (ltF a (suc b)))
      [kept,removed,inserted] [keys,keys,rows] := .cons first (.cons middle (.cons last .nil))
  have result := exact_OpenPackedNodeWeak 5 B α Γ _ _ fields
  simpa only [directCapTerm,tripleTerm,packedBody,rawCons] using result
#print axioms exact_OpenStatAddressCapBound
#print axioms exact_OpenStatInsertedCapBound
#print axioms exact_OpenStatDirectCapBound
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatDirectFieldBoundsProofV1
