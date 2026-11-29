module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaBodyTargetsV2

/-! Actual lexical parent windows supply the child membership used by
canonical lambda-body class and least alignment, at the same pushed context. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaWindowTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedWindowScalarAlgorithm (Settings)
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneSharedExchangeCalibrationTargetsV1 (lexicalExchangePrograms)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound stackMatrixSeed)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)

open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1 (ExchangeImagePrograms)

def OpenLexicalLambdaBodyWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase Pl)
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let Va := unitAuxSyntax V TV
    let H := shiftHitLiterals Va (matrixShiftHit Va)
    let Pex := lexicalExchangePrograms s F Decl TV HV (stackMatrixBound H)
    let X := structuralExchangeProgram Pex
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let Base := joinedBiAuxBase s X base Tg V TV baseM
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    let cv := typedContextGuard TV
    let i := finiteScalar (addressScalar cv TV Q L) (finiteCodes (sourceWindow K))
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx dom cod child : OTerm α),
      D B Γ (windowAt Q ctx (rawCons dom cod) (lambdaTerm dom child)) →
      D B Γ (windowAt Q (rawCons dom ctx) cod child)

def OpenLexicalLambdaBodyClassFromParents : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase Pl)
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let Va := unitAuxSyntax V TV
    let H := shiftHitLiterals Va (matrixShiftHit Va)
    let Pex := lexicalExchangePrograms s F Decl TV HV (stackMatrixBound H)
    let X := structuralExchangeProgram Pex
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let Base := joinedBiAuxBase s X base Tg V TV baseM
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    let cv := typedContextGuard TV
    let i := finiteScalar (addressScalar cv TV Q L) (finiteCodes (sourceWindow K))
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx dom cod a b : OTerm α),
      D B Γ (acceptEdge E ctx (rawCons dom cod) (lambdaTerm dom a) (lambdaTerm dom b)) →
      D B Γ (windowAt Q ctx (rawCons dom cod) (lambdaTerm dom a)) → D B Γ (windowAt Q ctx (rawCons dom cod) (lambdaTerm dom b)) →
      D B Γ (acceptEdge E (rawCons dom ctx) cod a b)

def OpenLexicalLambdaBodyLeastFromParents : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase Pl)
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let Va := unitAuxSyntax V TV
    let H := shiftHitLiterals Va (matrixShiftHit Va)
    let Pex := lexicalExchangePrograms s F Decl TV HV (stackMatrixBound H)
    let X := structuralExchangeProgram Pex
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let C := measuredStrictCover V TV baseM
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let Base := joinedBiAuxBase s X base Tg V TV baseM
    let E := recursiveTypedMemo Base
    let L := memoFilteredLeast C Base s
    let cv := typedContextGuard TV
    let i := finiteScalar (addressScalar cv TV Q L) (finiteCodes (sourceWindow K))
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx dom cod a b : OTerm α),
      D B Γ (acceptEdge E ctx (rawCons dom cod) (lambdaTerm dom a) (lambdaTerm dom b)) →
      D B Γ (windowAt Q ctx (rawCons dom cod) (lambdaTerm dom a)) → D B Γ (windowAt Q ctx (rawCons dom cod) (lambdaTerm dom b)) →
      ∀ k : OTerm α,
      D B Γ (programGraph L (suc k) ![rawCons dom ctx,cod,a]) →
      D B Γ (programGraph L (suc k) ![rawCons dom ctx,cod,b])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaWindowTargetsV1
