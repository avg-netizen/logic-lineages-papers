module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectArgumentTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectApplyTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixWindowsTargetsV2

/-! On the shared original tuple, each physical typed prefix application
computes its exact selected address from the original selected operands. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypedApplyTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneSharedExchangeCalibrationTargetsV1 (lexicalExchangePrograms)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1 (SelectedConstructorScratchStable)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneWrappedJoinedScratchObserverTargetsV1 (constructorScratchObserver)

open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneWrappedJoinedSelectLookupTargetsV1 (SelectLookupReports)

open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1 (selectApply checkSelectApply)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1 (rawSelectApplyTerm)

def OpenCommonPhysicalSelectApply : Prop :=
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
    HeaderedSyntaxLeaf V → OpenRankTypeGuards (sourceWindow K) Tg TV →
    ∀ (σ τ : Ty) (fn arg : Program 5) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (xs : Fin 5 → OTerm α) (ctx rawFn rawArg f a selected : OTerm α),
      let dom : OTerm α := numeral (encodeTy σ)
      let cod : OTerm α := numeral (encodeTy τ)
      let arrow : OTerm α := numeral (encodeTy (.arrow σ τ))
      let raw := rawSelectApplyTerm σ τ rawFn rawArg
      let qf := addressTerm ctx arrow f
      let qa := addressTerm ctx dom a
      let out := addressTerm ctx cod selected
      G B Γ cv (suc z) ![ctx] →
      D B Γ (windowAt Q ctx arrow rawFn) → D B Γ (windowAt Q ctx dom rawArg) →
      D B Γ (windowAt Q ctx cod raw) →
      G B Γ L (suc f) ![ctx,arrow,rawFn] → G B Γ L (suc a) ![ctx,dom,rawArg] →
      G B Γ L (suc selected) ![ctx,cod,raw] →
      G B Γ fn qf xs → G B Γ arg qa xs →
      G B Γ (selectApply L fn arg) out xs ∧ G B Γ (checkSelectApply i L fn arg) (suc z) xs

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypedApplyTargetsV1
