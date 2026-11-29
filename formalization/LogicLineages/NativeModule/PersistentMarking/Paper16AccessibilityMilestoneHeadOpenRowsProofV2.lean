module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadOpenRowsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadStepRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierMatchingProofV2

/-! Proof of the frozen `HeadLiteralWindowOpenRows`
(`Paper16AccessibilityMilestoneHeadOpenRowsTargetsV2`; Fable D2, 28 November 2026): the text of
Fable C2's `exact_ShapeLiteralWindowOpenRows` on the window of
`exact_HeadLiteralWindowStepRows`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneHeadOpenRowsProofV2

open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open Paper16AccessibilityMilestoneHeadStepRowsProofV2 (exact_HeadLiteralWindowStepRows)
open Paper16AccessibilityMilestoneCarrierMatchingProofV2
  (exact_CarrierMatchingFromSeedLeast exact_CarrierDownwardFromSeedLeast)
open Paper16AccessibilityMilestoneOpenRowsProofV2 (exact_AllTermsFromOpenRows)
open Paper16AccessibilityMilestoneHeadOpenRowsTargetsV2

theorem exact_HeadLiteralWindowOpenRows : HeadLiteralWindowOpenRows := by
  intro S K closed
  obtain ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
      shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards, headered,
      noGround, stored0, stored1, stored3, rest⟩ := exact_HeadLiteralWindowStepRows S K closed
  refine ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
    shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards, headered,
    noGround, stored0, stored1, stored3, fun c => ?_⟩
  obtain ⟨rules, k1, k2, typing, allTerms, general, fourRows, fromSubstitution, ground, shapes,
    threeRows, bound, lam⟩ := rest c
  exact ⟨rules, k1, k2, typing, allTerms, general, fourRows, fromSubstitution, ground, shapes,
    threeRows, bound, lam,
    exact_CarrierMatchingFromSeedLeast S K (sourceWindow K) A L₀ _ c rules general,
    exact_CarrierDownwardFromSeedLeast S K (sourceWindow K) A L₀ _ c rules general,
    fun P Q N bt rows =>
      exact_AllTermsFromOpenRows S K (sourceWindow K) A L₀ _ c closed guard rules general
        allTerms P Q N bt rows⟩

#print axioms exact_HeadLiteralWindowOpenRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneHeadOpenRowsProofV2
