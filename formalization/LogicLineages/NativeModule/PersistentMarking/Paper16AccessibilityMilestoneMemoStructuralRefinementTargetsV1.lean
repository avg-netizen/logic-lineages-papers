module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAlignedBodyWindowTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionDefinitions

/-! Actual typed memo edges refine the original structural raw edge.
Induct over the physical source/target pair; the auxiliary checker admits
one recursively typed child edge and equality of the other child. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneMemoStructuralRefinementTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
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
open Paper16AccessibilityMilestoneStructuralStackDroppedFrameTargetsV1 (lexicalStackFrame)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound stackMatrixSeed)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)

open ID1Completion.InternalClosedPrograms (allBlock)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalLiteralSingletonBoundOpenRowsProof (boundTerm)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1 (matrixBetaAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)

open ID1Completion.InternalAcceptance (branch constantZero)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalSparseRoundObservationTargets (observed closed)
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1 (functionObserver)

open NumberedWindowInternalLiteralBetaOperandAlignmentProof (AlignedBetaRow)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1 (argumentObserver)

open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)

open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalStrongInduction (below)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalSparsePair (pairTerm)

def refinementBefore {α : Type} (E : Program 4) (key : OTerm α) (v : Fin 4 → OTerm α) : Formula α :=
  eqn (pairTerm (v 2) (v 3)) key ⊓ acceptEdge E (v 0) (v 1) (v 2) (v 3)

def refinementLaw {α : Type} (E : Program 4) (X : Program 2) (key : OTerm α)
    (v : Fin 4 → OTerm α) : Formula α :=
  (refinementBefore E key v).imp (programGraph X (suc z) ![v 2,v 3])

def refinementBody {α : Type} (E : Program 4) (X : Program 2) (key : OTerm α) : Formula (α ⊕ Fin 4) :=
  refinementLaw E X (key.relabel Sum.inl) (fun i => .var (.inr i))

def refinementAt {α : Type} (E : Program 4) (X : Program 2) (key : OTerm α) : Formula α :=
  allBlock (refinementBody E X key)

def refinementPredicate {α : Type} (E : Program 4) (X : Program 2) : Formula (α ⊕ Fin 1) :=
  refinementAt E X (.var (.inr 0))

def refinementBelow {α : Type} (E : Program 4) (X : Program 2) (key : OTerm α) : Formula α :=
  below (refinementPredicate E X) key

def MemoRefinementStep (E : Program 4) (X : Program 2) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q r : OTerm α),
    D B Γ (refinementBelow E X (pairTerm q r)) →
    D B Γ (acceptEdge E ctx ty q r) → G B Γ X (suc z) ![q,r]

def MemoRefinementFromStep : Prop :=
  ∀ (E : Program 4) (X : Program 2), MemoRefinementStep E X →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q r : OTerm α),
      D B Γ (acceptEdge E ctx ty q r) → G B Γ X (suc z) ![q,r]

def PreviousMemoRefinement : Prop :=
  ∀ (E : Program 4) (X : Program 2) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (key ctx ty q r : OTerm α),
    D B Γ (ltF (pairTerm q r) key) → D B Γ (refinementBelow E X key) →
    D B Γ (acceptEdge E ctx ty q r) → G B Γ X (suc z) ![q,r]

def OpenActualMemoRawExchange : Prop :=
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
    let U := matrixBetaAt Va (matrixShiftHit Va)
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty q r : OTerm α),
      D B Γ (acceptEdge E ctx ty q r) → G B Γ X (suc z) ![q,r]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneMemoStructuralRefinementTargetsV1
