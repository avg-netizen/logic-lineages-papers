module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonInterchangeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageOperandsTargetsV1

/-! Replay the actual installed positive beta at the matrix image redex. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceSyntax lexicalInstanceShift lexicalInstanceProgram)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)

def OpenLexicalSingletonTwoOrderAtZero : Prop :=
  ∀ (F Decl TV HV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw outside inside mapped offset first left second right : OTerm α),
    let V := lexicalInstanceSyntax F Decl TV HV
    let M := boundInstance (lexicalInstanceShift F Decl TV HV)
    D B Γ (unary V (suc z) outside) →
    D B Γ (unary V (suc z) inside) →
    D B Γ (unary V (suc z) mapped) →
    D B Γ (matrixColumnReport true M outside offset inside mapped) →
    D B Γ (matrixColumnReport true M inside z raw first) →
    D B Γ (matrixColumnReport true M outside offset first left) →
    D B Γ (matrixColumnReport true M outside (suc offset) raw second) →
    D B Γ (matrixColumnReport true M mapped z second right) →
    D B Γ (eqn left right)

def OpenActualBetaImageRows : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let P := typedTermPrograms s F Decl DA R TV HV
    let V := zeroShiftSyntax P.syntaxGuard TV
    let Va := unitAuxSyntax V TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let M := boundInstance (lexicalInstanceShift F Decl TV HV)
    let U := lexicalInstanceProgram F Decl TV HV
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty dom cod outside depth inside body result newInside newBody right : OTerm α),
      D B Γ (unary Va (suc z) outside) →
      D B Γ (unary Va (suc z) inside) →
      D B Γ (programGraph U (suc result) ![inside,body]) →
      D B Γ (matrixColumnReport true M outside depth inside newInside) →
      D B Γ (matrixColumnReport true M outside (suc depth) body newBody) →
      D B Γ (matrixColumnReport true M outside depth result right) →
      D B Γ (windowAt Q ctx ty (auxiliaryTerm dom cod (lambdaTerm dom newBody) newInside)) →
      D B Γ (programGraph U (suc right) ![newInside,newBody])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsTargetsV1
