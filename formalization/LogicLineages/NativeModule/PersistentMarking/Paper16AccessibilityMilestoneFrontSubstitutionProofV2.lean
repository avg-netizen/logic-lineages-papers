module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFrontSubstitutionTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFrontRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV2

/-! Proof of the frozen `FrontLiteralWindowSubstitution`
(`Paper16AccessibilityMilestoneFrontSubstitutionTargetsV2`; Fable C, 28 November 2026): on the
window of `exact_FrontLiteralWindowRows`, the all-terms sentence follows from the rows of the
structural induction by `exact_TypedComputabilityFromSubstitution` (exported guard equation and
joined rules) and the window's own reduction `TypedCarrierComputability A c → AllTerms A c`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFrontSubstitutionProofV2

open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open Paper16AccessibilityMilestoneFrontRowsProofV2 (exact_FrontLiteralWindowRows)
open Paper16AccessibilityMilestoneSubstitutionInductionProofV2
  (exact_TypedComputabilityFromSubstitution)
open Paper16AccessibilityMilestoneFrontSubstitutionTargetsV2

theorem exact_FrontLiteralWindowSubstitution : FrontLiteralWindowSubstitution := by
  intro S K closed
  obtain ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
      shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards, rest⟩ :=
    exact_FrontLiteralWindowRows S K closed
  refine ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
    shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards,
    fun c => ?_⟩
  obtain ⟨rules, k1, k2, typing, allTerms, general, fourRows⟩ := rest c
  exact ⟨rules, k1, k2, typing, allTerms, general, fourRows, fun P rows =>
    allTerms (exact_TypedComputabilityFromSubstitution S K (sourceWindow K) A L₀ _ c P guard
      rules rows)⟩

#print axioms exact_FrontLiteralWindowSubstitution

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFrontSubstitutionProofV2
