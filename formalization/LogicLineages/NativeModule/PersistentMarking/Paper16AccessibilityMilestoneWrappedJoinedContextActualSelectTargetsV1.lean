module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectActualReplayTargetsV1

/-! The actual positive Select branch of the installed typed raw recipe
supplies all the original physical fields required by its terminal bound. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextActualSelectTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2
  (guardedTransparentSelectLeaf rawSelectFlag)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit annType)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open SourceComputabilityFormulaSupportProof (numeral)

def OpenPhysicalSelectFlagBound : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r flag index domains : OTerm α),
    D B Γ (eqn payload (rawCons (numeral 2) (packedBody [flag,index,domains]))) →
    D B Γ (bit rawSelectFlag ![q,payload,r]) →
    D B Γ (ltF flag (numeral 2))

def OpenActualContextSelectFuel : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1)
    (origin : Nat → Program 3),
    let s := fixed S K
    let P := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax P.syntaxGuard TV
    let Va := unitAuxSyntax V TV
    let Ann := annType F Decl
    let U := matrixBetaAt Va (matrixShiftHit Va)
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase P)
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let inner := guardedTransparentSelectLeaf Va Ann K origin
    let leaves := copyFrontLeaf S K (selectFrontLeaf Ann K inner)
    let leaf := withBetaLeaf Va U (headFrontLeaf (fAbsClosedFrontLeaf Va (labelFrontLeaf (leafAtAuxiliary leaves))))
    let old := typedStrictDualRaw C s leaf Ann base base Tg Va Tg
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q w r flag index domains n cap bound : OTerm α),
    let payload := rawCons (numeral 2) (packedBody [flag,index,domains])
    D B Γ (eqn w (rootWitnessTerm payload)) →
    D B Γ (windowAt Q ctx ty q) →
    D B Γ (programGraph old (suc z) ![ctx,ty,q,w,r]) →
    D B Γ (ltF q (suc n)) → D B Γ (ltF r (suc n)) → D B Γ (ltF n (suc cap)) →
    D B Γ (programGraph wrappedFuelLoop bound ![n,cap]) →
    D B Γ (ltF w (suc bound))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextActualSelectTargetsV1
