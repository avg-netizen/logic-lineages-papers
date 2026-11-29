module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D atom)
open NumberedWindowInternalAtomicRefinement (freeSource)
open NumberedWindowInternalProbeTargets (typedAt freshAt)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH chosenA)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- The actual fresh variable and accepted application are supplied together
at the installed arithmetic context and the original typed source address. -/
def FreshSourceApplication (A : InstalledWindow S K W) (c : Nat) : Prop :=
  ∀ (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (α : Type)
      (Γ : List (Formula α)) (x : OTerm α) (goal : Formula α),
    D A.presentation c Γ (typedAt (chosenH A.probes W) (.arrow σ τ) x) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (u t : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D A.presentation c Δ (freshAt (chosenA A.probes) (x.relabel j) u) →
      D A.presentation c Δ (carrierOn A c u) →
      D A.presentation c Δ (atom freeSource u) →
      D A.presentation c Δ (accepts (windowApp A) (x.relabel j) u t) →
      D A.presentation c Δ (goal.relabel j)) →
    D A.presentation c Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshTargetsV1
