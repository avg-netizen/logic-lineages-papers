module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageTargetsV1

/-! The two argument raws remain distinct. The original beta row is at the
literal argument; the actual pushed environment uses the canonical one. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaMixedTargetsV1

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

/-- The required argument transport for the literal beta output at one
body. The actual canonical bare matrix is sufficient for the continuation. -/
def InstalledBetaArgumentClassAt (Va : Program 1) (Q L : Program 3) (E : Program 4)
    (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (ctx dom cod literal canonical body original selected : OTerm α) : Prop :=
  let H := shiftHitLiterals Va (matrixShiftHit Va)
  let U := matrixBetaAt Va (matrixShiftHit Va)
  D B Γ (windowAt Q ctx dom literal) →
  D B Γ (windowAt Q ctx dom canonical) →
  D B Γ (acceptEdge E ctx dom literal canonical) →
  D B Γ (windowAt Q (rawCons dom ctx) cod body) →
  G B Γ U (suc original) ![literal,body] →
  G B Γ L (suc selected) ![ctx,cod,original] →
  ∀ (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      G B Δ (singletonMatrixValue (boundInstance H)) (suc image)
        ![canonical.relabel j,z,body.relabel j] →
      G B Δ L (suc (selected.relabel j)) ![ctx.relabel j,cod.relabel j,image] →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenSingletonBetaMatrixLeast : Prop :=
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
      (ctx parsed dom cod address arg a b left right selected : OTerm α),
      D B Γ (parserGraph (suc parsed) ctx) →
      G B Γ i (suc z) ![address] →
      D B Γ (addressReport address ctx dom arg) →
      G B Γ rawLeast arg ![address] →
      G B Γ Va (suc z) ![arg] →
      D B Γ (acceptEdge E (rawCons dom ctx) cod a b) →
      G B Γ (singletonMatrixValue (boundInstance H)) (suc left) ![arg,z,a] →
      G B Γ (singletonMatrixValue (boundInstance H)) (suc right) ![arg,z,b] →
      G B Γ L (suc selected) ![ctx,cod,left] →
      G B Γ L (suc selected) ![ctx,cod,right]

def OpenInstalledBetaMixedLeast : Prop :=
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
      (ctx parsed dom cod address literal canonical a b original pushed selected : OTerm α),
      D B Γ (parserGraph (suc parsed) ctx) →
      G B Γ i (suc z) ![address] →
      D B Γ (addressReport address ctx dom canonical) →
      G B Γ rawLeast canonical ![address] →
      G B Γ Va (suc z) ![canonical] →
      D B Γ (windowAt Q ctx dom literal) →
      D B Γ (windowAt Q ctx dom canonical) →
      D B Γ (acceptEdge E ctx dom literal canonical) →
      D B Γ (windowAt Q (rawCons dom ctx) cod a) →
      D B Γ (windowAt Q (rawCons dom ctx) cod b) →
      D B Γ (acceptEdge E (rawCons dom ctx) cod a b) →
      G B Γ U (suc original) ![literal,a] →
      G B Γ (singletonMatrixValue (boundInstance H)) (suc pushed) ![canonical,z,b] →
      G B Γ L (suc selected) ![ctx,cod,original] →
      InstalledBetaArgumentClassAt Va Q L E B Γ ctx dom cod literal canonical a original selected →
      G B Γ L (suc selected) ![ctx,cod,pushed]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaMixedTargetsV1
