module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildSelectionTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteWindowTargetsV1

/-! Raw tag-six inversion with canonical child minima, the actual scalar
addresses, and the actual original application guard. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildApplicationTargetsV1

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

def FixedTypeCodeList : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty), (fixed S K).types = finiteCodes (sourceWindow K)

def CanonicalAuxiliaryApplication : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (X oldBase : Program 2) (T V baseM : Program 1),
    let cv := A.contextGuard
    let tv := A.typeGuard
    let Tg := selectedBiAuxType s T tv
    let C := measuredStrictCover V tv baseM
    let base := finiteResultBase s oldBase
    let Q := joinedAuxiliaryWindow s base Tg V tv baseM
    let Base := joinedBiAuxBase s X base Tg V tv baseM
    let E := recursiveTypedMemo Base
    A.scalar = finiteScalar (addressScalar cv tv Q A.least) (finiteCodes W) →
    A.least = memoFilteredLeast C Base s →
    windowApp A = applicationGuard A.scalar A.least →
    MemoTransportLaws C s Q Base →
    MemoSelectedReports C s Base →
    OpenRankTypeGuards W Tg tv →
    s.types = finiteCodes W →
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

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildApplicationTargetsV1
