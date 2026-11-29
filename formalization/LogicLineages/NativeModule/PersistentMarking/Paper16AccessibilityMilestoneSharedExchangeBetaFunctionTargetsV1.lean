module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportCongruenceTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets

/-! Positive beta observations travel through the actual typed lambda
class while the same canonical argument is held on the tape. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1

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

def lambdaBetaProbe : Program 5 :=
  .composition (header 2 2) (fun _ : Fin 1 => .projection 0)

def guardedLambdaBetaObserver (U : Program 2) (L : Program 3) : Program 5 :=
  branch lambdaBetaProbe (constantZero 5) (functionObserver U L)

def OpenPositiveLambdaBetaGuard : Prop :=
  ∀ (U : Program 2) (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom cod arg f selected : OTerm α),
    D B Γ (observed (guardedLambdaBetaObserver U L) ctx dom cod arg f (suc selected)) ↔
      D B Γ (programGraph (header 2 2) (suc z) ![f]) ∧
      D B Γ (observed (functionObserver U L) ctx dom cod arg f (suc selected))

structure LambdaBetaArgument (i Va : Program 1) (Q : Program 3)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (ctx parsed dom address arg : OTerm α) : Prop where
  context : D B Γ (parserGraph (suc parsed) ctx)
  scalar : G B Γ i (suc z) ![address]
  fields : D B Γ (addressReport address ctx dom arg)
  raw : G B Γ rawLeast arg ![address]
  rawSyntax : G B Γ Va (suc z) ![arg]
  typed : D B Γ (windowAt Q ctx dom arg)

def OpenGuardedLambdaBetaClosure : Prop :=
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
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx parsed dom cod address arg selected : OTerm α),
      LambdaBetaArgument i Va Q B Γ ctx parsed dom address arg →
      D B Γ (closed E (guardedLambdaBetaObserver U L) ctx (rawCons dom cod) dom cod arg (suc selected))

def OpenGuardedLambdaBetaClass : Prop :=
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
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx parsed dom cod address arg f canon selected : OTerm α),
      LambdaBetaArgument i Va Q B Γ ctx parsed dom address arg →
      D B Γ (observed (guardedLambdaBetaObserver U L) ctx dom cod arg f (suc selected)) →
      D B Γ (leastOnGraph C E s ctx (rawCons dom cod) f canon) →
      D B Γ (observed (guardedLambdaBetaObserver U L) ctx dom cod arg canon (suc selected))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1
