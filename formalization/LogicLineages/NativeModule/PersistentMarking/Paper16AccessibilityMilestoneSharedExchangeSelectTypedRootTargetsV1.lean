module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectRouteReplayTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1

/-! The installed outer Select and Copy masks preserve the actual inner
positive Select route on the original typed raw machine. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTypedRootTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (guardedTransparentSelectLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (rawSelectLookupCheck)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixMaskTargetsV2 (rawSelectPrefixMask)
open SourceComputabilityFormulaSupportProof (numeral)

def SelectTypedRootIntro : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (s : Settings) (Ann V rawT T : Program 1)
    (U rawBase base : Program 2) (origin : Nat → Program 3),
    let inner := guardedTransparentSelectLeaf V Ann K origin
    let leaves := copyFrontLeaf S K (selectFrontLeaf Ann K inner)
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty f ann label bs es flag index domains r : OTerm α),
    let q := labelOutput f ann (suc label) bs es
    let payload := rawCons (numeral 2) (packedBody [flag,index,domains])
    let w := rootWitnessTerm payload
    let xs := ![q,payload,r]
    D B Γ (bit (inner 2) xs) →
    D B Γ (bit rawSelectLookupCheck xs) →
    D B Γ (bit (rawSelectPrefixMask Ann K) xs) →
    D B Γ (bit (guard 2 3) xs) →
    LabelEndpointReports B Γ V (coveredMemoWindow C s rawBase rawT V) (strictSealedWindow C s base T) ctx ty q r →
    G B Γ raw (suc z) ![ctx,ty,q,w,r] ∧
      G B Γ (frameSlot 0 1) payload ![q,w,r]

def OpenSelectTypedRoot : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (s : Settings) (Ann V rawT T : Program 1)
    (U rawBase base : Program 2) (origin : Nat → Program 3),
    let inner := guardedTransparentSelectLeaf V Ann K origin
    let leaves := copyFrontLeaf S K (selectFrontLeaf Ann K inner)
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r flag index domains : OTerm α),
    let payload := rawCons (numeral 2) (packedBody [flag,index,domains])
    let xs := ![q,payload,r]
    D B Γ (eqn w (rootWitnessTerm payload)) →
    G B Γ raw (suc z) ![ctx,ty,q,w,r] →
    D B Γ (bit (inner 2) xs) ∧
      D B Γ (bit rawSelectLookupCheck xs) ∧ D B Γ (bit (rawSelectPrefixMask Ann K) xs) ∧
      D B Γ (bit (guard 2 3) xs)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectTypedRootTargetsV1
