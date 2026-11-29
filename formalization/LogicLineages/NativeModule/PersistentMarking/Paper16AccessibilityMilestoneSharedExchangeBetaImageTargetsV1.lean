module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFullFrameTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportInstalledMatrixTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFramePushTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowTargets

/-! Installed beta and singleton stack agree on their common raw argument.
The least comparison uses the original lexical context, memo, and scalar. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageTargetsV1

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

def betaStackEntries {α : Type} (dom address : OTerm α) : OTerm α :=
  rawCons (rawCons dom address) z

def boundTransferPoint {α : Type} (F J : Program 3) (a b depth ty index out : OTerm α) : Formula α :=
  (programGraph F out ![a,depth,boundTerm ty index]).imp
    (programGraph J out ![b,depth,boundTerm ty index])

def boundTransferBody {α : Type} (F J : Program 3) (a b : OTerm α) : Formula (α ⊕ Fin 4) :=
  let v : Fin 4 → OTerm (α ⊕ Fin 4) := fun i => .var (.inr i)
  boundTransferPoint F J (a.relabel Sum.inl) (b.relabel Sum.inl) (v 0) (v 1) (v 2) (v 3)

def boundTransfer {α : Type} (F J : Program 3) (a b : OTerm α) : Formula α :=
  allBlock (boundTransferBody F J a b)

def OpenSingletonStackBoundTransfer : Prop :=
  ∀ (Va : Program 1), HeaderedSyntaxLeaf Va →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (dom address arg : OTerm α),
    let H := shiftHitLiterals Va (matrixShiftHit Va)
    G B Γ rawLeast arg ![address] →
    G B Γ Va (suc z) ![arg] →
    D B Γ (boundTransfer (boundInstance H) (stackMatrixBound H) arg (betaStackEntries dom address))

def OpenSingletonMatrixTransfer : Prop :=
  ∀ (F J : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (a b depth q out : OTerm α),
    D B Γ (boundTransfer F J a b) →
    G B Γ (singletonMatrixValue F) out ![a,depth,q] →
    G B Γ (singletonMatrixValue J) out ![b,depth,q]

def OpenInstalledBetaImageSingleton : Prop :=
  ∀ (Va : Program 1), HeaderedSyntaxLeaf Va →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (dom address arg q image : OTerm α),
    let H := shiftHitLiterals Va (matrixShiftHit Va)
    let U := matrixBetaAt Va (matrixShiftHit Va)
    G B Γ rawLeast arg ![address] →
    G B Γ Va (suc z) ![arg] →
    G B Γ U (suc image) ![arg,q] →
    G B Γ (stackMatrixSeed H) (suc image) ![betaStackEntries dom address,z,q]

def OpenInstalledBetaImageLeast : Prop :=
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
      (ctx parsed dom cod address arg a b left right selected : OTerm α),
      D B Γ (parserGraph (suc parsed) ctx) →
      G B Γ i (suc z) ![address] →
      D B Γ (addressReport address ctx dom arg) →
      G B Γ rawLeast arg ![address] →
      G B Γ Va (suc z) ![arg] →
      D B Γ (windowAt Q (rawCons dom ctx) cod a) →
      D B Γ (windowAt Q (rawCons dom ctx) cod b) →
      D B Γ (acceptEdge E (rawCons dom ctx) cod a b) →
      G B Γ U (suc left) ![arg,a] →
      G B Γ U (suc right) ![arg,b] →
      G B Γ L (suc selected) ![ctx,cod,left] →
      G B Γ L (suc selected) ![ctx,cod,right]

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaImageTargetsV1
