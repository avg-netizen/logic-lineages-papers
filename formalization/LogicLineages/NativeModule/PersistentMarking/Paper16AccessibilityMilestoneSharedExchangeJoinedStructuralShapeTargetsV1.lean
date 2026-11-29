module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildSelectionTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteWindowTargetsV1

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildShapeTargetsV1

/-! The unchanged original structural shape row with a physical
finite-membership report from the actual joined window. -/
@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneRawDepthChildSelectionTargetsV2 (MemoTransportLaws)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepthAt)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)

open PositiveArithmeticOperators
open Paper16AccessibilityMilestoneRawDepthChildCasesTargetsV1 (ApplicationContinuation)
open Paper16AccessibilityMilestoneRawDepthChildShapeTargetsV1 (StructuralShapeRow)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepth)
open Paper16AccessibilityMilestoneBoundNeutralTargetsV2 (boundSource)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms typedOn)
open Paper16AccessibilityMilestoneTargetsV2 (CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (GroundNotLambda)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)

def JoinedWindowFiniteMembership (s : Settings) (Q : Program 3) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw : OTerm α),
    Nonempty (Derivation B Γ (windowAt Q ctx ty raw)) →
    Nonempty (Derivation B Γ (literalMembership s.types ty))

def CanonicalAuxiliaryApplicationOnJoined : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (X base : Program 2) (T V baseM : Program 1),
    let cv := A.contextGuard
    let tv := A.typeGuard
    let Tg := selectedBiAuxType s T tv
    let C := measuredStrictCover V tv baseM
    let Q := joinedAuxiliaryWindow s base Tg V tv baseM
    let Base := joinedBiAuxBase s X base Tg V tv baseM
    let E := recursiveTypedMemo Base
    A.scalar = finiteScalar (addressScalar cv tv Q A.least) (finiteCodes W) →
    A.least = memoFilteredLeast C Base s →
    windowApp A = applicationGuard A.scalar A.least →
    MemoTransportLaws C s Q Base →
    MemoSelectedReports C s Base →
    OpenRankTypeGuards W Tg tv →
    s.types = finiteCodes W → JoinedWindowFiniteMembership s Q →
    ∀ (c : Nat) (α : Type) (Γ : List (Formula α))
      (n q ctx ty raw dom cod fn arg f a : OTerm α),
      let x := addressTerm ctx (rawCons dom cod) f
      let u := addressTerm ctx dom a
      let P := auxiliaryTerm dom cod fn arg
      D A.presentation c Γ (rawDepthAt (suc n) q) →
      D A.presentation c Γ (addressReport q ctx ty raw) →
      D A.presentation c Γ (unary cv (suc z) ctx) →
      D A.presentation c Γ (windowAt Q ctx ty raw) →
      D A.presentation c Γ (programGraph A.least (suc raw) ![ctx,ty,raw]) →
      D A.presentation c Γ (eqn raw P) →
      D A.presentation c Γ (leastOnGraph C E s ctx (rawCons dom cod) fn f) →
      D A.presentation c Γ (leastOnGraph C E s ctx dom arg a) →
      D A.presentation c Γ (eqn ty cod) ∧
      D A.presentation c Γ (literalMembership (finiteCodes W) (rawCons dom cod)) ∧
      D A.presentation c Γ (literalMembership (finiteCodes W) dom) ∧
      D A.presentation c Γ (rawDepthAt n x) ∧ D A.presentation c Γ (carrierOn A c x) ∧
      D A.presentation c Γ (rawDepthAt n u) ∧ D A.presentation c Γ (carrierOn A c u) ∧
      D A.presentation c Γ (accepts (windowApp A) x u q)

def RawDepthApplicationCasesOnJoined : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (X base : Program 2) (T V baseM : Program 1),
    let cv := A.contextGuard
    let tv := A.typeGuard
    let Tg := selectedBiAuxType s T tv
    let C := measuredStrictCover V tv baseM
    let Q := joinedAuxiliaryWindow s base Tg V tv baseM
    let Base := joinedBiAuxBase s X base Tg V tv baseM
    A.scalar = finiteScalar (addressScalar cv tv Q A.least) (finiteCodes W) →
    A.least = memoFilteredLeast C Base s →
    MemoTransportLaws C s Q Base →
    MemoSelectedReports C s Base →
    OpenRankTypeGuards W Tg tv →
    s.types = finiteCodes W → JoinedWindowFiniteMembership s Q →
    ∀ (c : Nat) (τ : Ty), CarrierTypingCases A c →
    ∀ (α : Type) (Γ : List (Formula α)) (n q ctx ty raw dom cod fn arg : OTerm α) (goal : Formula α),
      D A.presentation c Γ (rawDepthAt (suc n) q) →
      D A.presentation c Γ (carrierOn A c q) →
      D A.presentation c Γ (typedOn A τ q) →
      D A.presentation c Γ (addressReport q ctx ty raw) →
      D A.presentation c Γ (windowAt Q ctx ty raw) →
      D A.presentation c Γ (programGraph A.least (suc raw) ![ctx,ty,raw]) →
      D A.presentation c Γ (eqn raw (auxiliaryTerm dom cod fn arg)) →
      ApplicationContinuation A c τ Γ n q goal →
      D A.presentation c Γ goal

def JoinedRawDepthShape : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (X base : Program 2) (T V baseM : Program 1),
    let cv := A.contextGuard
    let tv := A.typeGuard
    let Tg := selectedBiAuxType s T tv
    let C := measuredStrictCover V tv baseM
    let Q := joinedAuxiliaryWindow s base Tg V tv baseM
    let Base := joinedBiAuxBase s X base Tg V tv baseM
    A.scalar = finiteScalar (addressScalar cv tv Q A.least) (finiteCodes W) →
    A.least = memoFilteredLeast C Base s →
    MemoTransportLaws C s Q Base →
    MemoSelectedReports C s Base →
    OpenRankTypeGuards W Tg tv →
    s.types = finiteCodes W → JoinedWindowFiniteMembership s Q →
    StoredTypeLeaf 0 2 base → StoredTypeLeaf 1 2 base → StoredTypeLeaf 3 1 base →
    ∀ (c : Nat) (P : StackPrograms),
      P.depth = rawDepth → P.bound = boundSource → P.head = constructorHead →
      CarrierShapeCases A c Q → CarrierTypingCases A c → GroundNotLambda A c →
      StructuralShapeRow A c P

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeJoinedStructuralShapeTargetsV1
