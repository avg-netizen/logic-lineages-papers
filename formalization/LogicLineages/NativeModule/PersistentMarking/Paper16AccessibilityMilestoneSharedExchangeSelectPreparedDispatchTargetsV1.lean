module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectActualReplayTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectImageReplayTargetsV1

/-! The arbitrary object witness transport uses named programs. The pointwise
image callback retains the exact old program and actual new window inputs. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph lookupGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsTargetsV1 (SelectRootAt)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectRoutes)
open Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupTargetsV1 (SelectIndexedImage)
open Paper16AccessibilityMilestoneSharedExchangeSelectTapeProbesTargetsV1 (SelectTapeShape)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (rawSelectFlag guardedTransparentSelectLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit annType)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectPrefixTerm)
open SourceComputabilityFormulaSupportProof (numeral)

def SelectPreparedImageAt (K : List Ty) (Q : Program 3) (Wrapped : Program 5) (B : Positive (Fin 1)) : Prop :=
  ∀ (M : Program 3) (domains : List Ty) (τ : Ty) (α : Type) (Γ : List (Formula α))
    (arg depth ctx ty r f ann label bs es flag index types decoded suffix picked image : OTerm α) (extra : Bool),
    let q := labelOutput f ann (suc label) bs es
    let payload := rawCons (numeral 2) (packedBody [flag,index,types])
    (domains,τ) ∈ selectRoutes K →
    (if extra then (∃ n : OTerm α, D B Γ (eqn flag (suc n))) else D B Γ (eqn flag z)) →
    D B Γ (eqn ty (numeral (encodeTy τ))) →
    D B Γ (eqn ann (numeral (encodeTy τ))) →
    D B Γ (eqn types (numeral (pack (domains.map encodeTy)))) →
    D B Γ (eqn r (rawSelectPrefixTerm f label bs es τ image domains)) →
    D B Γ (bit rawSelectFlag ![q,payload,r]) →
    SelectIndexedImage M B Γ arg depth index (if extra then es else bs) picked decoded suffix image →
    D B Γ (windowAt Q ctx ty q) →
    D B Γ (windowAt Q ctx ty r) →
    G B Γ Wrapped (suc z) ![ctx,ty,q,rootWitnessTerm payload,r]

def SelectPreparedDispatch (K : List Ty) (Q : Program 3) (Wrapped : Program 5) (B : Positive (Fin 1)) : Prop :=
  ∀ (M : Program 3) (domains : List Ty) (τ : Ty) (α : Type) (Γ : List (Formula α))
    (input depth targetCtx ty q payload r left right f ann label bs es flag index fieldTypes code picked tail : OTerm α)
    (extra : Bool),
    (domains,τ) ∈ selectRoutes K →
    SelectTapeShape B Γ q payload f ann label bs es flag index fieldTypes extra →
    D B Γ (eqn ty (numeral (encodeTy τ))) →
    D B Γ (eqn ann (numeral (encodeTy τ))) →
    D B Γ (eqn fieldTypes (numeral (pack (domains.map encodeTy)))) →
    D B Γ (eqn r (rawSelectPrefixTerm f label bs es τ picked domains)) →
    D B Γ (bit rawSelectFlag ![q,payload,r]) →
    D B Γ (parserGraph (suc code) (if extra then es else bs)) →
    D B Γ (dropGraph (suc tail) index code) →
    D B Γ (lookupGraph picked index code) →
    D B Γ (memberGraph code picked) →
    D B Γ (matrixColumnReport true M input depth q left) →
    D B Γ (matrixColumnReport true M input depth r right) →
    D B Γ (windowAt Q targetCtx ty left) → D B Γ (windowAt Q targetCtx ty right) →
    G B Γ Wrapped (suc z) ![targetCtx,ty,left,rootWitnessTerm payload,right]

def OpenSelectPreparedDispatch : Prop :=
  ∀ K Q Wrapped B, SelectPreparedImageAt K Q Wrapped B → SelectPreparedDispatch K Q Wrapped B

def OpenActualSelectPreparedImageAt : Prop :=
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
    let leaves := copyFrontLeaf S K (selectFrontLeaf Ann K (guardedTransparentSelectLeaf Va Ann K origin))
    let leaf := withBetaLeaf Va U (headFrontLeaf (fAbsClosedFrontLeaf Va (labelFrontLeaf (leafAtAuxiliary leaves))))
    let old := typedStrictDualRaw C s leaf Ann base base Tg Va Tg
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
  ∀ (A : InstalledWindow S K (sourceWindow K)) (fuel : Nat),
    SelectRootAt A fuel old → SelectPreparedImageAt K Q A.raw (sourceBody A.presentation fuel)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectPreparedDispatchTargetsV1
