module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTypedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixImagesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCopyHeadRowsTargetsV2

/-! Replay the original Copy rule on both actual substitution images
and reattach its checked installed constructor guard. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixReplayTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneCommonTupleCopyHeadRowsTargetsV2 (CopyRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1 (guardedTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1 (copyReplayPairs copyOwnerListTerm copyPayload)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open SourceComputabilityFormulaSupportProof (numeral)

def OpenCopyMatrixWrappedRaw : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (s : Settings) (Ann V rawT T : Program 1)
    (U rawBase base : Program 2) (origin leaves : Nat → Program 3) (wrapped : Program 5),
    let covered := coveredMemoWindow C s rawBase rawT V
    let strict := strictSealedWindow C s base T
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    leaves 3 = copyFrontLeaf S K (guardedTransparentCopyLeaf S K V origin) 3 →
    CopyRootAt raw wrapped →
  ∀ (M : Program 3) (f g : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth ctx ty k bs es left right : OTerm α),
    let q := labelOutput (numeral f) (numeral (declaration g).1) (suc k) bs es
    let r := markInput (numeral g) (copyOwnerListTerm (numeral f) k bs es (declaration g).2)
    (f,g) ∈ copyReplayPairs S K →
    D B Γ (unary (literalMember (fixed S K).window.2) (suc z) (numeral f)) →
    D B Γ (matrixColumnReport true M input depth q left) →
    D B Γ (matrixColumnReport true M input depth r right) →
    LabelEndpointReports B Γ V covered strict ctx ty left right →
    G B Γ wrapped (suc z) ![ctx,ty,left,rootWitnessTerm copyPayload,right]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixReplayTargetsV1
