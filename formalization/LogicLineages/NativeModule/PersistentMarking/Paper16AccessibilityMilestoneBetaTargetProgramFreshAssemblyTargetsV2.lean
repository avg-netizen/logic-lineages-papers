module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralEnrichedCanonicalChildProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaShapeTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy ChildClosed)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralNormalizedAuxSyntaxProof (unitAuxSyntax)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (WindowEndpoints)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralRankForwardRowsProof (OpenRankTypeGuards)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (searchedBeta)

open NumberedWindowInternalAtomicRefinement (freeSource)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (CarrierShapeCases)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The remaining raw fresh substitution law on the actual typed
lambda and free-variable representatives. -/
def FreshRawInstance (Q : Program 3) (U : Program 2) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (u ctx result dom cod fn arg bind body : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (addressReport u ctx dom arg)) →
    Nonempty (Derivation B Γ (atom freeSource u)) →
    Nonempty (Derivation B Γ (eqn result (rawCons dom cod))) →
    Nonempty (Derivation B Γ (eqn fn (rawLambdaTerm bind body))) →
    Nonempty (Derivation B Γ (windowAt Q ctx result fn)) →
    Nonempty (Derivation B Γ (windowAt Q ctx dom arg)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (r : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (fn.relabel j) (rawLambdaTerm (dom.relabel j) (body.relabel j)))) →
      Nonempty (Derivation B Δ (programGraph U (suc r) ![arg.relabel j,body.relabel j])) →
      Nonempty (Derivation B Δ (windowAt Q (ctx.relabel j) (cod.relabel j) r)) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

/-- The exact free-variable existence field of the open rows. -/
def SearchedVariableTarget (A : InstalledWindow S K W) (C : Program 3) (s : Settings)
    (U : Program 2) (c : Nat) : Prop :=
  ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (u w : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (carrierOn A c u) →
      D A.presentation c Δ (atom freeSource u) →
      D A.presentation c Δ (betaTarget (searchedBeta A C s U) (x.relabel j) u w) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

def SearchedVariableTargetFromRaw : Prop :=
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
    WindowEndpoints Q E → Preserves E L₀ → MemoSelectedReports C s Base →
    OpenRankTypeGuards W Tg A.typeGuard → ChildClosed W →
    A.probes.applicationGuard = windowApp A →
    FreshRawInstance Q U →
    ∀ c : Nat, CarrierShapeCases A c Q → SearchedVariableTarget A C s U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2
