module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentBottomTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1

/-! The accepted original bottom certificate remains a genuine directed
certificate on the images of a positive free substitution. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomImageTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralAtomicRawShapeProof (bottomTerm)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift lexicalInstanceProgram)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomFront bottomPayload)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeTransparentLabelTargetsV1 (LabelEndpointReports)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralSyntax)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenWrappedBottomLeafRead : Prop :=
  ∀ (V Ann : Program 1) (U : Program 2) (origin leaves : Nat → Program 3),
    leaves 7 = bottomFront V Ann origin 7 →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q payload r ty : OTerm α),
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    D B Γ (unary Ann ty q) →
    D B Γ (bit (leafAtAuxiliary leaf 7) ![q,payload,r]) →
    D B Γ (eqn r (bottomTerm ty)) ∧ D B Γ (eqn q (bottomTerm ty)).not

def OpenFreeBottomMatrixReplay : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (s : Settings)
    (F Decl TV HV rawT T cv tv i : Program 1) (rawBase base H : Program 2)
    (Q L : Program 3) (Qc : ConstructorPrograms) (origin leaves : Nat → Program 3),
    let V := lexicalInstanceSyntax F Decl TV HV
    let Ann := annType F Decl
    let U := lexicalInstanceProgram F Decl TV HV
    let M := boundInstance (lexicalInstanceShift F Decl TV HV)
    let covered := coveredMemoWindow C s rawBase rawT V
    let strict := strictSealedWindow C s base T
    let leaf := withBetaLeaf V U (headFrontLeaf (fAbsClosedFrontLeaf V (labelFrontLeaf (leafAtAuxiliary leaves))))
    let raw := typedStrictDualRaw C s leaf Ann rawBase base rawT V T
    let wrapped := constructorExt S K C cv tv i Q L H Qc raw
    leaves 7 = bottomFront V Ann origin 7 →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom name depth ctx ty q payload r left right : OTerm α),
    let arg := namedTerm 0 dom name
    D B Γ (unary V (suc z) arg) →
    D B Γ (unary (structuralSyntax Ann TV HV) (suc z) q) →
    D B Γ (unary Ann ty q) →
    D B Γ (bit (leafAtAuxiliary leaf 7) ![q,payload,r]) →
    D B Γ (matrixColumnReport true M arg depth q left) →
    D B Γ (matrixColumnReport true M arg depth r right) →
    D B Γ (unary Ann ty left) →
    LabelEndpointReports B Γ V covered strict ctx ty left right →
    G B Γ wrapped (suc z) ![ctx,ty,left,rootWitnessTerm bottomPayload,right]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBottomImageTargetsV1
