module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramWitnessRowTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalNeutralFactsTargets (D atom direct)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalProbeTargets (typedAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z hopCodeTerm)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTargetsV2 (betaSearch)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

def searchedBeta (A : InstalledWindow S K W) (C : Program 3) (s : Settings) (U : Program 2) : Program 3 :=
  betaSearch (windowApp A) (windowHop A) A.least C s U

def SearchedPhysicalRows (A : InstalledWindow S K W) (C : Program 3) (s : Settings)
    (U : Program 2) (c : Nat) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (x u w : OTerm α) (goal : Formula α),
    D A.presentation c Γ (betaTarget (searchedBeta A C s U) x u w) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (t q r after : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (accepts (windowApp A) (x.relabel j) (u.relabel j) t) →
      D A.presentation c Δ (direct A.presentation (windowHop A) c t (w.relabel j)) →
      D A.presentation c Δ (programGraph (windowHop A) (suc z)
        ![t,hopCodeTerm after q (rootWitnessTerm betaPayload) r,w.relabel j]) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

/-- The frozen `LambdaInvariantRows.targetTyped` field at the searched
physical beta program on this same installed window. -/
def SearchedTargetTyped (A : InstalledWindow S K W) (C : Program 3) (s : Settings)
    (U : Program 2) (c : Nat) : Prop :=
  ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x u w : OTerm α),
    D A.presentation c Γ (carrierOn A c x) →
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    D A.presentation c Γ (atom neutralSource x).not →
    D A.presentation c Γ (betaTarget (searchedBeta A C s U) x u w) →
    D A.presentation c Γ (carrierOn A c w) ∧
      D A.presentation c Γ (typedAt (chosenH A.probes W) τ w)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1

