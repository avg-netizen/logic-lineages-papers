module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixContextTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1

/-! The original lambda contextual branch of the scoped raw matrix induction. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixStepTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameOpenPartsProof (LambdaParts)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1 (lexicalInstanceShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonTailTargetsV1 (singletonContext)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (RootMatrixTape rootMatrixResult)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit annType)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2 (FiveLocalRootReattachmentsAt)

open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open Paper16AccessibilityMilestoneCommonTupleRawMatrixInductionTargetsV1 (rawMatrixBelow rawMatrixOutput)

def OpenActualLambdaMatrixStep : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (F Decl DA R TV HV fallback : Program 1)
    (leaf : Nat → Program 3) (Qr : ConstructorPrograms),
    let s := fixed S K
    let Pl := typedTermPrograms s F Decl DA R TV HV
    let Tg := selectedBiAuxType s (finiteTypeProgram s TV) TV
    let base := coherentBase (lexicalFormer s F Decl DA R TV HV) (lexicalBase Pl)
    let V := zeroShiftSyntax Pl.syntaxGuard TV
    let Va := unitAuxSyntax V TV
    let baseM := namedMeasureBase (actualTermMeasure fallback)
    let Q := lexicalFreshWindow s F Decl DA R TV HV baseM
    let C := measuredStrictCover V TV baseM
    let M := boundInstance (lexicalInstanceShift F Decl TV HV)
    let Ann := annType F Decl
    let other := headOther (typedConstructorFrames Ann)
    let old := typedStrictDualRaw C s leaf Ann base base Tg Va Tg
    let P := atomicRoot (root (leafAtAuxiliary leaf))
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (A : InstalledWindow S K (sourceWindow K)),
      A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar Q A.least
        (chosenH A.probes (sourceWindow K)) Qr old →
      ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (strict : Bool)
        (input freeType freeName depth src dst ty q w r left right parsed d a inner e b : OTerm α),
      FiveLocalRootReattachmentsAt B old A.raw leaf →
      D B Γ (if strict then eqn input (namedTerm 0 freeType freeName) else eqn z z) →
      D B Γ (matrixContextAt (singletonContext Pl) input depth src dst) →
      D B Γ (parserGraph (suc parsed) dst) →
      RootMatrixTape B Γ Va Q M A.raw input depth src dst ty q w r left right →
      D B Γ (windowAt Q src ty r) →
      LambdaParts B Γ q w r d a inner e b →
      D B Γ (bit (ownRun P (fullLambdaFallback other)) ![a,inner,b]) →
      D B Γ (rawMatrixBelow Va (singletonContext Pl) Q M A.raw strict w) →
      D B Γ (rawMatrixOutput strict A.raw dst ty left right)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaMatrixStepTargetsV1
