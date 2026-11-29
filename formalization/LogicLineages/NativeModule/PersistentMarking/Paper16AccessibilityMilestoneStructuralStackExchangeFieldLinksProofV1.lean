module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Recover field equality/computations at the exact original raw tags.
Frozen target SHA-256 `92ccbf8249e8bcb19909aa37759797bf1b1de9697c60da59477512df8c5204a2`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (strictTransport)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalAuxExchangeMemoOpenStepCodeProof (unaryGraph binaryGraph)
open NumberedWindowInternalAuxExchangeMemoStepTargets (rawSource rawTarget)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenSparsePairStrict)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelope (field)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1 (exact_OpenExchangeRankColumnLookup)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteProofV1 (exact_OpenPackedExchangeField)
open Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

theorem exact_ExchangeFieldRuns : ExchangeFieldRuns := by
  intro left right i B α Γ xs fs gs earlier later a b
  have leftData := exact_OpenPackedExchangeField B α Γ (numeral left) fs i earlier
  have rightData := exact_OpenPackedExchangeField B α Γ (numeral right) gs i later
  exact ⟨unaryGraph (field i) rawSource (fs.getD i z) _ xs leftData a,
    unaryGraph (field i) rawTarget (gs.getD i z) _ xs rightData b⟩

theorem exact_ExchangeFieldsBinaryReport : ExchangeFieldsBinaryReport := by
  intro P i B α Γ xs a b v left right
  exact ⟨fun held => compositionRecover P ![sourceField i,targetField i] v xs ![a,b] held
      (fun j => Fin.cases left (Fin.cases right (fun k => Fin.elim0 k)) j),
    fun held => binaryGraph P (sourceField i) (targetField i) v a b xs held left right⟩

private theorem knownMember (fs : List (OTerm α)) (i : Nat) (below : i < fs.length) :
    fs.getD i z ∈ fs := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem below]
  exact List.getElem_mem below

theorem exact_ExchangeRecursiveFieldReport : ExchangeRecursiveFieldReport := by
  intro terms H Dec Bag left right i B α Γ prior old v fs gs a b xs pair table aValue bValue fBound gBound
  have ltLeft := exact_PackedRawFieldBound B α Γ (numeral left) fs (fs.getD i z) (knownMember fs i fBound)
  have ltRight := exact_PackedRawFieldBound B α Γ (numeral right) gs (gs.getD i z) (knownMember gs i gBound)
  let child := pairTerm (fs.getD i z) (gs.getD i z)
  have lower := exact_OpenSparsePairStrict B α Γ (fs.getD i z) (gs.getD i z) a b ltLeft ltRight
  have atKey : D B Γ (ltF child (suc prior)) :=
    strictTransport child (suc prior) child (pairTerm a b) ⟨refl child⟩ pair lower
  obtain ⟨f,g⟩ := exact_ExchangeFieldRuns left right i B α Γ xs fs gs fBound gBound aValue bValue
  exact exact_OpenExchangeRankColumnLookup terms H Dec Bag (sourceField i) (targetField i)
    B α Γ prior old (fs.getD i z) (gs.getD i z) v table atKey f g

#print axioms exact_ExchangeFieldRuns
#print axioms exact_ExchangeFieldsBinaryReport
#print axioms exact_ExchangeRecursiveFieldReport

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeFieldLinksProofV1
