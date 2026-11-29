module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFreeBottomTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeTargetsV2

/-! Discharge the original bottom certificate and the only possible
loss of strictness when the inserted term is a free variable. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentBottomTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralAtomicRawShapeProof (bottomTerm)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomFront bottomPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralSyntax)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenBottomLeafDistinct : Prop :=
  ∀ (V Ann : Program 1) (old : Nat → Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (q payload r : OTerm α),
    D B Γ (bit (bottomFront V Ann old 7) ![q,payload,r]) →
    D B Γ (eqn q r).not

def OpenFreeMatrixImageDistinctFromBottom : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom name depth raw image ty : OTerm α),
    let arg := namedTerm 0 dom name
    D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg) →
    D B Γ (unary (structuralSyntax (annType F Decl) TV HV) (suc z) raw) →
    D B Γ (matrixColumnReport true (boundInstance (lexicalInstanceShift F Decl TV HV))
      arg depth raw image) →
    D B Γ (eqn raw (bottomTerm ty)).not →
    D B Γ (eqn image (bottomTerm ty)).not

def OpenTransparentBottomTypedRaw : Prop :=
  ∀ (C : Program 3) (s : Settings) (F Decl V rawT T : Program 1) (U rawBase base : Program 2)
    (origin leaves : Nat → Program 3),
    HeaderedSyntaxLeaf V →
    leaves 7 = bottomFront V (annType F Decl) origin 7 →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q : OTerm α),
    let Ann := annType F Decl
    let r := bottomTerm ty
    let covered := coveredMemoWindow C s rawBase rawT V
    let strict := strictSealedWindow C s base T
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    D B Γ (unary Ann ty q) →
    D B Γ (eqn q r).not →
    LabelEndpointReports B Γ V covered strict ctx ty q r →
    G B Γ raw (suc z) ![ctx,ty,q,rootWitnessTerm bottomPayload,r]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentBottomTargetsV1
