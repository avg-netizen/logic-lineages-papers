module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV1

/-! Retape the finite physical reports in a fixed relative scope. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupTargetsV1 (SelectIndexedImage)
open Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV1 (SelectPreparedImageAt)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectFlag)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)
open SourceComputabilityFormulaSupportProof (numeral)

def OpenSelectPreparedRetape : Prop :=
  ∀ (K : List Ty) (Q : Program 3) (Wrapped : Program 5) (B : Positive (Fin 1)),
    SelectPreparedImageAt K Q Wrapped B →
  ∀ (M : Program 3) (domains : List Ty) (τ : Ty) (α : Type) (Γ : List (Formula α))
    (arg depth ctx ty q payload r left right f ann label bs es flag index types picked decoded suffix image : OTerm α)
    (extra : Bool),
    let q' := labelOutput f ann (suc label) bs es
    let p' := rawCons (numeral 2) (packedBody [flag,index,types])
    (domains,τ) ∈ selectRoutes K →
    (if extra then (∃ n : OTerm α, D B Γ (eqn flag (suc n))) else D B Γ (eqn flag z)) →
    D B Γ (eqn payload p') →
    D B Γ (eqn ty (numeral (encodeTy τ))) →
    D B Γ (eqn ann (numeral (encodeTy τ))) →
    D B Γ (eqn types (numeral (pack (domains.map encodeTy)))) →
    D B Γ (eqn right (rawSelectPrefixTerm f label bs es τ image domains)) →
    D B Γ (eqn left q') →
    D B Γ (bit rawSelectFlag ![q,payload,r]) →
    SelectIndexedImage M B Γ arg depth index (if extra then es else bs) picked decoded suffix image →
    D B Γ (windowAt Q ctx ty left) → D B Γ (windowAt Q ctx ty right) →
    G B Γ Wrapped (suc z) ![ctx,ty,left,rootWitnessTerm payload,right]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedRetapeTargetsV1
