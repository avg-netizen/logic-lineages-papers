module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyLowerTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchOriginTargetsV1

/-! The canonical target scratch is compared using the actual parsed raw
target slots. Every physical member has the source owner, inherited slots
and predecessor label. Each selected child retains its own typed tape. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyMembersTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open NumberedWindowInternalLiteralSingletonShiftHitAtomsMachineProof (shiftHitLiterals)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalCoherenceTargetsV1 (coherentBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFormer lexicalFreshWindow)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCommonTupleConstructorRawTargetsV2 (constructorProgramsAt)
open Paper16AccessibilityMilestoneConstructorCoordinatesMeasureTargetsV1 (actualTermMeasure)
open Paper16AccessibilityMilestoneSharedExchangeCalibrationTargetsV1 (lexicalExchangePrograms)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (DeclarationTypeFit)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeObservedAttachTargetsV1 (structuralExchangeProgram)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)

open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)

open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1 (testCopyBag)

/-- The physical content of an owner-mapped raw argument list, at the exact
decoded member. This condition speaks only about raw parsing and the owner
node fields, before the least, scalar, sort, and constructor guards run. -/
def PhysicalCopyMembers (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (rawArgs head predecessor bases extras : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (decoded child : OTerm β) (goal : Formula β),
    (∀ h ∈ Γ, h.relabel j ∈ Δ) →
    D B Δ (unary parsedPayload decoded (rawArgs.relabel j)) →
    D B Δ (memberGraph decoded child) →
    (∀ (γ : Type) (k : β → γ) (Θ : List (Formula γ)) (ann : OTerm γ),
      (∀ h ∈ Δ, h.relabel k ∈ Θ) →
      D B Θ (eqn (child.relabel k) (labelOutput ((head.relabel j).relabel k) ann
        ((predecessor.relabel j).relabel k) ((bases.relabel j).relabel k) ((extras.relabel j).relabel k))) →
      D B Θ (goal.relabel k)) →
    D B Δ goal

def OpenCanonicalCopyBag : Prop :=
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
    let L := memoFilteredLeast C Base s
    let cv := typedContextGuard TV
    let i := finiteScalar (addressScalar cv TV Q L) (finiteCodes (sourceWindow K))
    let Qc := constructorProgramsAt S K i Q L
    DeclarationTypeFit Decl → HeaderedSyntaxLeaf V →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
      (ctx ty seed target src dst head ann label bases extras targetHead rawArgs : OTerm α),
      D B Γ (eqn seed (labelOutput head ann (suc label) bases extras)) →
      D B Γ (eqn target (markInput targetHead rawArgs)) →
      D B Γ (programGraph L (suc src) ![ctx,ty,seed]) →
      D B Γ (programGraph L (suc dst) ![ctx,ty,target]) →
      PhysicalCopyMembers B Γ rawArgs head label bases extras →
      D B Γ (Accepted (testCopyBag i (guardedChildLeast Q L) (K.map encodeTy) Qc)
        (addressTerm ctx ty dst) (addressTerm ctx ty src))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyMembersTargetsV2
