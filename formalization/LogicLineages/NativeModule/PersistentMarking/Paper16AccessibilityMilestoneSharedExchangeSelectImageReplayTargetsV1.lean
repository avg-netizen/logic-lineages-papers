module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTypedRootTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupTargetsV1

/-! Assemble the exact original typed raw certificate once the literal
matrix image, route and original window probes have been read. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectImageReplayTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupTargetsV1 (SelectIndexedImage)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (guardedTransparentSelectLeaf rawSelectFlag)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)
open SourceComputabilityFormulaSupportProof (numeral)
open Spine (ArrowPrefix)

def OpenSelectIndexedTypedReplay : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (s : Settings) (Ann V rawT T : Program 1)
    (U rawBase base : Program 2) (origin : Nat → Program 3),
    let leaves := copyFrontLeaf S K (selectFrontLeaf Ann K (guardedTransparentSelectLeaf V Ann K origin))
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let old := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
  ∀ (M : Program 3) (domains : List Ty) (τ : Ty) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth ctx ty r f ann label bs es flag index fieldTypes decoded suffix picked image : OTerm α) (extra : Bool),
    let q := labelOutput f ann (suc label) bs es
    let payload := rawCons (numeral 2) (packedBody [flag,index,fieldTypes])
    let w := rootWitnessTerm payload
    let xs := ![q,payload,r]
    (domains,τ) ∈ selectRoutes K →
    (if extra then (∃ k : OTerm α, D B Γ (eqn flag (suc k))) else D B Γ (eqn flag z)) →
    D B Γ (eqn ann (numeral (encodeTy τ))) →
    D B Γ (eqn fieldTypes (numeral (pack (domains.map encodeTy)))) →
    D B Γ (eqn r (rawSelectPrefixTerm f label bs es τ image domains)) →
    D B Γ (unary Ann (numeral (encodeTy (ArrowPrefix domains τ))) image) →
    D B Γ (bit rawSelectFlag xs) →
    SelectIndexedImage M B Γ arg depth index (if extra then es else bs) picked decoded suffix image →
    LabelEndpointReports B Γ V (coveredMemoWindow C s rawBase rawT V) (strictSealedWindow C s base T) ctx ty q r →
    G B Γ old (suc z) ![ctx,ty,q,w,r] ∧
      G B Γ (frameSlot 0 1) payload ![q,w,r] ∧ D B Γ (bit (guard 2 3) xs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectImageReplayTargetsV1
