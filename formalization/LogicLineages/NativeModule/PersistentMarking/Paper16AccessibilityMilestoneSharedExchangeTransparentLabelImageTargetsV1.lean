module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesTargetsV1

/-! The original Mark and Lower certificates on the actual pair of
positive substitution matrix images. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelImageTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
  (forwardLabelLeaf markInput labelOutput markPayload lowerPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenTransparentLabelMatrixRaw : Prop :=
  ∀ (C : Program 3) (s : Settings) (Ann Decl V rawT T : Program 1) (U rawBase base : Program 2)
    (origin leaves : Nat → Program 3),
    leaves 0 = forwardLabelLeaf V Decl origin 0 →
    leaves 1 = forwardLabelLeaf V Decl origin 1 →
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth ctx ty head stored stamp baseArgs extras left right : OTerm α),
    let covered := coveredMemoWindow C s rawBase rawT V
    let strict := strictSealedWindow C s base T
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    let ms := markInput head baseArgs
    let mt := labelOutput head stored stamp baseArgs z
    let ls := labelOutput head stored (suc stamp) baseArgs extras
    let lt := labelOutput head stored stamp baseArgs extras
    (D B Γ (unary Decl stored head) →
      D B Γ (matrixColumnReport true M arg depth ms left) →
      D B Γ (matrixColumnReport true M arg depth mt right) →
      LabelEndpointReports B Γ V covered strict ctx ty left right →
      G B Γ raw (suc z) ![ctx,ty,left,rootWitnessTerm (markPayload stamp),right]) ∧
    (D B Γ (matrixColumnReport true M arg depth ls left) →
      D B Γ (matrixColumnReport true M arg depth lt right) →
      LabelEndpointReports B Γ V covered strict ctx ty left right →
      G B Γ raw (suc z) ![ctx,ty,left,rootWitnessTerm lowerPayload,right])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelImageTargetsV1
