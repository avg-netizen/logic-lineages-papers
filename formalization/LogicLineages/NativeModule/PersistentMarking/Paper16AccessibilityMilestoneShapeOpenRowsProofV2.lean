module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneShapeOpenRowsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneShapeRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierMatchingProofV2

/-! Proof of the frozen `ShapeLiteralWindowOpenRows`
(`Paper16AccessibilityMilestoneShapeOpenRowsTargetsV2`; Fable C2, 28 November 2026): the window
is the one of `exact_ShapeLiteralWindowRows`, unchanged; the three added conjuncts are
`exact_CarrierMatchingFromSeedLeast`, `exact_CarrierDownwardFromSeedLeast` and
`exact_AllTermsFromOpenRows` at the window's exported guard equation, joined rules, K2 for
arbitrary carriers and reduction `TypedCarrierComputability A c → AllTerms A c`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneShapeOpenRowsProofV2

open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open Paper16AccessibilityMilestoneShapeRowsProofV2 (exact_ShapeLiteralWindowRows)
open Paper16AccessibilityMilestoneCarrierMatchingProofV2
  (exact_CarrierMatchingFromSeedLeast exact_CarrierDownwardFromSeedLeast)
open Paper16AccessibilityMilestoneOpenRowsProofV2 (exact_AllTermsFromOpenRows)
open Paper16AccessibilityMilestoneShapeOpenRowsTargetsV2

theorem exact_ShapeLiteralWindowOpenRows : ShapeLiteralWindowOpenRows := by
  intro S K closed
  obtain ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
      shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards, headered,
      noGround, rest⟩ := exact_ShapeLiteralWindowRows S K closed
  refine ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
    shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards, headered,
    noGround, fun c => ?_⟩
  obtain ⟨rules, k1, k2, typing, allTerms, general, fourRows, fromSubstitution, ground, shapes,
    threeRows⟩ := rest c
  exact ⟨rules, k1, k2, typing, allTerms, general, fourRows, fromSubstitution, ground, shapes,
    threeRows,
    exact_CarrierMatchingFromSeedLeast S K (sourceWindow K) A L₀ _ c rules general,
    exact_CarrierDownwardFromSeedLeast S K (sourceWindow K) A L₀ _ c rules general,
    fun P Q N bt rows =>
      exact_AllTermsFromOpenRows S K (sourceWindow K) A L₀ _ c closed guard rules general
        allTerms P Q N bt rows⟩

#print axioms exact_ShapeLiteralWindowOpenRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneShapeOpenRowsProofV2
