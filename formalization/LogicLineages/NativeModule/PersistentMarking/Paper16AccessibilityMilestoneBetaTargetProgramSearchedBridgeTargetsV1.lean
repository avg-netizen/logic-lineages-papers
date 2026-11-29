module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramAlignedSourceTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedBetaOutcomeProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralJoinedBetaOutcomeProof (BetaOutcomeAt)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (CanReverse)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (searchedBeta)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Exact frozen `LambdaInvariantRows.outcomeTarget` at the concrete searched beta program. -/
def SearchedOutcomeTarget (A : InstalledWindow S K W) (L₀ C : Program 3) (s : Settings)
    (U : Program 2) (c : Nat) : Prop :=
  ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x u t y : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (accepts (windowApp A) x u t) →
    D A.presentation c Γ (direct A.presentation (windowHop A) c t y) →
    BetaOutcomeAt (sourceBody A.presentation c) Γ A.scalar L₀ A.least U x u y
      (betaTarget (searchedBeta A C s U) x u y)

/-- Reconstruct an accepting candidate from each aligned beta row
on the same literal finite window. -/
def SearchedOutcomeTargetOnLiteralWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (X base U : Program 2) (T V baseM : Program 1)
    (leaves : Nat → Program 3) (other : Program 3),
    let Tg := selectedBiAuxType s T A.typeGuard
    let Va := unitAuxSyntax V A.typeGuard
    let C := measuredStrictCover V A.typeGuard baseM
    let Q := joinedAuxiliaryWindow s base Tg V A.typeGuard baseM
    let Base := joinedBiAuxBase s X base Tg V A.typeGuard baseM
    let E := recursiveTypedMemo Base
    let L₀ := packedLeastOn C E s
    A.raw = guardedRaw (strictDualRaw C s (withBetaLeaf Va U leaves) other base base Tg Va Tg) →
    A.least = memoFilteredLeast C Base s →
    A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least) (finiteCodes W) →
    CanReverse Base → WindowEndpoints Q E → Preserves E L₀ → MemoSelectedReports C s Base →
    OpenRankTypeGuards W Tg A.typeGuard →
    ∀ c : Nat, SearchedOutcomeTarget A L₀ C s U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1

