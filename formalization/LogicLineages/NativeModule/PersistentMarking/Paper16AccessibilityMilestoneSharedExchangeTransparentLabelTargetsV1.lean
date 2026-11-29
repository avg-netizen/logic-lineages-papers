module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRawIntroTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafProof

/-! Construct the original typed raw certificates for literal Mark and
one-step Lower when their transparent leaves have been installed. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1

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
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
  (forwardLabelLeaf markInput labelOutput markPayload lowerPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

structure LabelEndpointReports (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (V : Program 1) (covered strict : Program 3) (ctx ty q r : OTerm α) : Prop where
  sourceSyntax : D B Γ (unary V (suc z) q)
  targetSyntax : D B Γ (unary V (suc z) r)
  sourceCovered : D B Γ (windowAt covered ctx ty q)
  targetCovered : D B Γ (windowAt covered ctx ty r)
  sourceStrict : D B Γ (windowAt strict ctx ty q)
  targetStrict : D B Γ (windowAt strict ctx ty r)

def OpenTransparentLabelTypedRaw : Prop :=
  ∀ (C : Program 3) (s : Settings) (Ann Decl V rawT T : Program 1) (U rawBase base : Program 2)
    (origin leaves : Nat → Program 3),
    leaves 0 = forwardLabelLeaf V Decl origin 0 →
    leaves 1 = forwardLabelLeaf V Decl origin 1 →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty head stored stamp baseArgs extras : OTerm α),
    let covered := coveredMemoWindow C s rawBase rawT V
    let strict := strictSealedWindow C s base T
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    let ms := markInput head baseArgs
    let mt := labelOutput head stored stamp baseArgs z
    let ls := labelOutput head stored (suc stamp) baseArgs extras
    let lt := labelOutput head stored stamp baseArgs extras
    (D B Γ (unary Decl stored head) →
      LabelEndpointReports B Γ V covered strict ctx ty ms mt →
      G B Γ raw (suc z) ![ctx,ty,ms,rootWitnessTerm (markPayload stamp),mt]) ∧
    (LabelEndpointReports B Γ V covered strict ctx ty ls lt →
      G B Γ raw (suc z) ![ctx,ty,ls,rootWitnessTerm lowerPayload,lt])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1
