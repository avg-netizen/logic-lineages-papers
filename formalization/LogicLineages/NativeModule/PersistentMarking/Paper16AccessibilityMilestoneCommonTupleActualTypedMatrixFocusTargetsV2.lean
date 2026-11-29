module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeTargetsV2

/-! Discharge the two image annotations from actual chosen-window reports,
in the original arbitrary source body, before rebuilding typed contexts. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusTargetsV2
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)

def OpenActualTypedMatrixFocus : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1) (bound : Program 3),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (input depth position left right ls rs a b mappedLeft mappedRight ms mt ma mb ctx ty : OTerm α),
      D B Γ (parserGraph (suc ls) left) → D B Γ (parserGraph (suc rs) right) →
      D B Γ (parserGraph (suc ms) mappedLeft) → D B Γ (parserGraph (suc mt) mappedRight) →
      D B Γ (programGraph (typedFocus (annType F Decl)) (rawCons a b) ![position,left,right]) →
      D B Γ (programGraph (matrixArgumentValue bound) mappedLeft ![input,depth,left]) →
      D B Γ (programGraph (matrixArgumentValue bound) mappedRight ![input,depth,right]) →
      D B Γ (programGraph (singletonMatrixValue bound) (suc ma) ![input,depth,a]) →
      D B Γ (programGraph (singletonMatrixValue bound) (suc mb) ![input,depth,b]) →
      D B Γ (windowAt Q ctx ty ma) → D B Γ (windowAt Q ctx ty mb) →
      D B Γ (programGraph (typedFocus (annType F Decl)) (rawCons ma mb) ![position,mappedLeft,mappedRight])
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusTargetsV2
