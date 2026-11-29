module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRouteTargetsV1

/-! The exact original finite Select route gives the three-slot positive
leaf and the same physical reports needed by the existing outer masks. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectRouteReplayTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1 (SelectTapeShape)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2
  (rawSelectFlag rawSelectParsed rawSelectDrop guardedTransparentSelectLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (rawSelectLookupCheck rawSelectSeed)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2 (rawSelectPrefixMask)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open Spine (ArrowPrefix)

def OpenSelectRouteReplayLeaf : Prop :=
  ∀ (V Ann : Program 1) (K : List Ty) (origin : Nat → Program 3)
    (domains : List Ty) (τ : Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r f ann label bs es flag index fieldTypes selected : OTerm α) (extra : Bool),
    let xs := ![q,payload,r]
    (domains,τ) ∈ selectRoutes K →
    SelectTapeShape B Γ q payload f ann label bs es flag index fieldTypes extra →
    D B Γ (eqn ann (numeral (encodeTy τ))) →
    D B Γ (eqn fieldTypes (numeral (pack (domains.map encodeTy)))) →
    D B Γ (eqn r (rawSelectPrefixTerm f label bs es τ selected domains)) →
    D B Γ (unary Ann (numeral (encodeTy (ArrowPrefix domains τ))) selected) →
    D B Γ (unary V (suc z) q) → D B Γ (unary V (suc z) r) →
    D B Γ (programGraph rawSelectSeed selected xs) →
    D B Γ (bit rawSelectLookupCheck xs) →
    D B Γ (bit rawSelectFlag xs) →
    D B Γ (bit (nonzeroBit rawSelectParsed) xs) →
    D B Γ (bit (nonzeroBit rawSelectDrop) xs) →
    D B Γ (bit (guardedTransparentSelectLeaf V Ann K origin 2) xs) ∧
      D B Γ (bit rawSelectLookupCheck xs) ∧ D B Γ (bit (rawSelectPrefixMask Ann K) xs) ∧
      D B Γ (bit (guard 2 3) xs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectRouteReplayTargetsV1
