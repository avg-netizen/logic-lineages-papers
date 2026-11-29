module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneShapeTypingTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneShapeWindowProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFreshCarrierProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneDomainClosureProofV2

/-! Proof of the frozen `ShapeLiteralWindowTyping`
(`Paper16AccessibilityMilestoneShapeTypingTargetsV2`; Fable D, 28 November 2026): the text of
`Paper16AccessibilityMilestoneFrontTypingProofV2` (Fable B2, untouched) run on
`exact_ShapeLiteralWindowWithSeedLeast`. K1 is re-closed by instantiating
`exact_FreshCarrierOnFrontWindow`, which is stated for arbitrary inner leaves, at
`lambdaClipWindow base₀` and `selectedValidity V₀`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneShapeTypingProofV2

open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open Paper16AccessibilityMilestoneFreshApplicationTargetsV2 (FreshAddressCarrier)
open Paper16AccessibilityMilestoneDomainClosureProofV2 (exact_OriginalWindowDomain)
open Paper16AccessibilityMilestoneShapeWindowProofV2 (exact_ShapeLiteralWindowWithSeedLeast)
open Paper16AccessibilityMilestoneFreshCarrierProofV2 (exact_FreshCarrierOnFrontWindow)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneShapeTypingTargetsV2

theorem exact_ShapeLiteralWindowTyping : ShapeLiteralWindowTyping := by
  intro S K closed
  obtain ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
      shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards, rest⟩ :=
    exact_ShapeLiteralWindowWithSeedLeast S K closed
  refine ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
    shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards,
    fun c => ?_⟩
  obtain ⟨rules, k2, typing, allTerms⟩ := rest c
  have k1 : FreshAddressCarrier A c :=
    exact_FreshCarrierOnFrontWindow S K (sourceWindow K) A (fixed S K) X (lambdaClipWindow base₀)
      T (selectedValidity V₀) baseM₀ scalar leastCode selected guards
      (exact_OriginalWindowDomain K closed) c
  have split := typing k1
  exact ⟨rules, k1, k2, split, allTerms split⟩

#print axioms exact_ShapeLiteralWindowTyping

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneShapeTypingProofV2
