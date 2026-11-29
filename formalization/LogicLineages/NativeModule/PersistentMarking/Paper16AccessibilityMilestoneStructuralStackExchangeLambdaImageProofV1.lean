module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! A smaller original body exchange induces the literal image lambda exchange or equality.
Frozen target SHA-256 `18b68103be10cef4de78fe069538592752e1fd23758d6f443e6b052f37079ba8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenSparsePairStrict)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparsePair (pairTerm fieldCons)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1 (exact_MatrixProjectedLambda)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_PackedRawFieldBound)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1 (exact_ExchangeDisjunctionMap)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermPartsProofV1 (exact_OpenExchangeTermParts)
open Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageCoreProofV1 (exact_SparseConsCongruence)
open SourceComputabilityFormulaSupportProof (numeral)

theorem exact_OpenExchangeLambdaImage : OpenExchangeLambdaImage := by
  intro H Dec Bag bound B α Γ input depth dom dom' q r x y X M a b l rr held sx sy smaller
  have rises := exact_OpenSparsePairStrict B α Γ q r a b
    (exact_PackedRawFieldBound B α Γ (numeral 2) [dom,q] q (by simp))
    (exact_PackedRawFieldBound B α Γ (numeral 2) [dom',r] r (by simp))
  have parts := exact_OpenExchangeTermParts H Dec Bag 2 2 B α Γ [dom,q] [dom',r]
    (by decide) rfl rfl
  obtain ⟨original⟩ := parts.mp held
  have sameBinder : D B Γ (eqn dom dom') := ⟨.conjunctionLeft original⟩
  have children : G B Γ X (suc z) ![q,r] := ⟨.conjunctionRight original⟩
  have mapped := smaller rises children sx sy
  refine ⟨exact_MatrixProjectedLambda bound input depth dom q x sx,
    exact_MatrixProjectedLambda bound input depth dom' r y sy,?_⟩
  apply exact_ExchangeDisjunctionMap B α Γ (eqn x y) (programGraph X (suc z) ![x,y])
    (eqn l rr) (programGraph X (suc z) ![l,rr]) _ _ mapped
  · let Δ := (eqn x y) :: Γ
    have eq : D B Δ (eqn dom dom') := sameBinder.map (Derivation.weakening (fun _ h => List.mem_cons_of_mem _ h))
    have mid := exact_SparseConsCongruence B α Δ x y z z ⟨.hypothesis List.mem_cons_self⟩ ⟨refl z⟩
    have inner := exact_SparseConsCongruence B α Δ dom dom' (rawCons x z) (rawCons y z) eq mid
    exact exact_SparseConsCongruence B α Δ (numeral 2) (numeral 2) _ _ ⟨refl (numeral 2)⟩ inner
  · let Δ := programGraph X (suc z) ![x,y] :: Γ
    obtain ⟨eq⟩ := sameBinder.map (Derivation.weakening (fun _ h => List.mem_cons_of_mem _ h) :
      Derivation B Γ (eqn dom dom') → Derivation B Δ (eqn dom dom'))
    apply (exact_OpenExchangeTermParts H Dec Bag 2 2 B α Δ [dom,x] [dom',y] (by decide) rfl rfl).mpr
    exact ⟨.conjunctionIntroduction eq (.hypothesis List.mem_cons_self)⟩

#print axioms exact_OpenExchangeLambdaImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeLambdaImageProofV1
