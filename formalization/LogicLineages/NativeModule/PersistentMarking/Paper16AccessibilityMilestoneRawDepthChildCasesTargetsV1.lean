module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildApplicationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTypingTargetsV1

/-! Canonical application case of the source induction, in the exact
continuation shape of the frozen structural dispatcher. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1 (finiteResultBase)
open Paper16AccessibilityMilestoneRawDepthChildSelectionTargetsV2 (MemoTransportLaws)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (rawDepthAt)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn typedOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def ApplicationContinuation (A : InstalledWindow S K W) (c : Nat) (τ : Ty)
    {α : Type} (Γ : List (Formula α)) (n q : OTerm α) (goal : Formula α) : Prop :=
  ∀ σ : Ty, (.arrow σ τ : Ty) ∈ K →
    ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (x u : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (rawDepthAt (n.relabel j) x) →
      D A.presentation c Δ (carrierOn A c x) →
      D A.presentation c Δ (typedOn A (.arrow σ τ) x) →
      D A.presentation c Δ (rawDepthAt (n.relabel j) u) →
      D A.presentation c Δ (carrierOn A c u) →
      D A.presentation c Δ (typedOn A σ u) →
      D A.presentation c Δ (accepts (windowApp A) x u (q.relabel j)) →
      D A.presentation c Δ (goal.relabel j)

def RawDepthApplicationCases : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (X oldBase : Program 2) (T V baseM : Program 1),
    let cv := A.contextGuard
    let tv := A.typeGuard
    let Tg := selectedBiAuxType s T tv
    let C := measuredStrictCover V tv baseM
    let base := finiteResultBase s oldBase
    let Q := joinedAuxiliaryWindow s base Tg V tv baseM
    let Base := joinedBiAuxBase s X base Tg V tv baseM
    A.scalar = finiteScalar (addressScalar cv tv Q A.least) (finiteCodes W) →
    A.least = memoFilteredLeast C Base s →
    MemoTransportLaws C s Q Base →
    MemoSelectedReports C s Base →
    OpenRankTypeGuards W Tg tv →
    s.types = finiteCodes W →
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

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildCasesTargetsV1
