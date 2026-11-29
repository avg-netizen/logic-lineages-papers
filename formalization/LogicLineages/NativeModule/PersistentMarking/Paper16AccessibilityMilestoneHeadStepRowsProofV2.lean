module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadStepRowsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneHeadRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBoundStepProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaStepProofV2

/-! Proof of the frozen `HeadLiteralWindowStepRows`
(`Paper16AccessibilityMilestoneHeadStepRowsTargetsV2`; Fable D2, 28 November 2026): on the window
of `exact_HeadLiteralWindowRows`, the exported raw code, least code, stored-type law at bottom
keys and typing split are the hypotheses of `exact_BoundStepOnHeadWindow` and
`exact_LambdaStepOnHeadWindow`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneHeadStepRowsProofV2

open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)
open Paper16AccessibilityMilestoneHeadRowsProofV2 (exact_HeadLiteralWindowRows)
open Paper16AccessibilityMilestoneBoundStepTargetsV2 (BoundStep)
open Paper16AccessibilityMilestoneBoundStepProofV2 (exact_BoundStepOnHeadWindow)
open Paper16AccessibilityMilestoneLambdaStepTargetsV2 (LambdaStep)
open Paper16AccessibilityMilestoneLambdaStepProofV2 (exact_LambdaStepOnHeadWindow)
open Paper16AccessibilityMilestoneHeadStepRowsTargetsV2

theorem exact_HeadLiteralWindowStepRows : HeadLiteralWindowStepRows := by
  intro S K closed
  obtain ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
      shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards, headered,
      noGround, stored0, stored1, stored3, rest⟩ :=
    exact_HeadLiteralWindowRows S K closed
  let Tg := selectedBiAuxType (fixed S K) T A.typeGuard
  let V := variableFrontSyntax A.typeGuard (selectedValidity V₀)
  let base := variableFrontWindow Tg (lambdaClipWindow (atomTypeFront base₀))
  refine ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
    shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards, headered,
    noGround, stored0, stored1, stored3, fun c => ?_⟩
  obtain ⟨rules, k1, k2, typing, allTerms, general, four, subst, ground, shapes, three⟩ := rest c
  have bound : BoundStep A c :=
    exact_BoundStepOnHeadWindow S K (sourceWindow K) A (fixed S K) base Tg V
      (namedMeasureBase baseM₀) _ _ leaves other _ raw leastCode stored3 c
  have lam : LambdaStep A c :=
    exact_LambdaStepOnHeadWindow S K (sourceWindow K) A (fixed S K) base Tg V
      (namedMeasureBase baseM₀) _ _ leaves other _ raw leastCode stored3 c typing
  exact ⟨rules, k1, k2, typing, allTerms, general, four, subst, ground, shapes, three, bound, lam⟩

#print axioms exact_HeadLiteralWindowStepRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneHeadStepRowsProofV2
