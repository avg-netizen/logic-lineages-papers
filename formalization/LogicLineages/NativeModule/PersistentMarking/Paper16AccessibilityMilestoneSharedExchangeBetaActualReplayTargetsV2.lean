module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsRawTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageRowsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBetaTargetsV2

/-! Actual original beta root replay on the same installed lexical window. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceShift lexicalInstanceSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)

open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)

open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit annType)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)

def OpenActualBetaTypedImage : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (F Decl DA R TV HV fallback : Program 1) (Qrow : ConstructorPrograms) (leaves : Nat → Program 3),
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
    let front := fAbsClosedFrontLeaf Va (labelFrontLeaf (leafAtAuxiliary leaves))
    let leaf := withBetaLeaf Va U (headFrontLeaf front)
    let old := typedStrictDualRaw C s leaf Ann base base Tg Va Tg
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar Q A.least (chosenH A.probes W) Qrow old →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty dom cod inner body r : OTerm α),
      let q := auxiliaryTerm dom cod (lambdaTerm dom body) inner
      D B Γ (programGraph U (suc r) ![inner,body]) →
      D B Γ (windowAt Q ctx ty q) → D B Γ (windowAt Q ctx ty r) →
      D B Γ (programGraph A.raw (suc z) ![ctx,ty,q,rootWitnessTerm betaPayload,r])

def OpenActualBetaRootRead : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (F Decl DA R TV HV fallback : Program 1) (Qrow : ConstructorPrograms) (leaves : Nat → Program 3),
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
    let front := fAbsClosedFrontLeaf Va (labelFrontLeaf (leafAtAuxiliary leaves))
    let leaf := withBetaLeaf Va U (headFrontLeaf front)
    let old := typedStrictDualRaw C s leaf Ann base base Tg Va Tg
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar Q A.least (chosenH A.probes W) Qrow old →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty q w r : OTerm α) (goal : Formula α),
      D B Γ (eqn w (rootWitnessTerm betaPayload)) →
      D B Γ (programGraph A.raw (suc z) ![ctx,ty,q,w,r]) →
      (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (dom cod inner body : OTerm β),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        D B Δ (eqn (q.relabel j) (auxiliaryTerm dom cod (lambdaTerm dom body) inner)) →
        D B Δ (unary Va (suc z) inner) →
        D B Δ (programGraph U (suc (r.relabel j)) ![inner,body]) →
        D B Δ (goal.relabel j)) → D B Γ goal

def OpenActualBetaMatrixReplay : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (F Decl DA R TV HV fallback : Program 1) (Qrow : ConstructorPrograms) (leaves : Nat → Program 3),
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
    let front := fAbsClosedFrontLeaf Va (labelFrontLeaf (leafAtAuxiliary leaves))
    let leaf := withBetaLeaf Va U (headFrontLeaf front)
    let old := typedStrictDualRaw C s leaf Ann base base Tg Va Tg
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar Q A.least (chosenH A.probes W) Qrow old →
    ∀ (fuel : Nat) (α : Type) (Γ : List (Formula α))
      (sourceCtx targetCtx ty outside depth q w r left right : OTerm α),
      let B := sourceBody A.presentation fuel
      let M := boundInstance (lexicalInstanceShift F Decl TV HV)
      D B Γ (eqn w (rootWitnessTerm betaPayload)) →
      D B Γ (programGraph A.raw (suc z) ![sourceCtx,ty,q,w,r]) →
      D B Γ (unary Va (suc z) outside) →
      D B Γ (matrixColumnReport true M outside depth q left) →
      D B Γ (matrixColumnReport true M outside depth r right) →
      D B Γ (windowAt Q targetCtx ty left) → D B Γ (windowAt Q targetCtx ty right) →
      D B Γ (programGraph A.raw (suc z) ![targetCtx,ty,left,w,right])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaActualReplayTargetsV2
