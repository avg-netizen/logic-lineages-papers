module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneShapeRowsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneShapeTypingProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneGeneralSeedLeastProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowOpenProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneGroundNotLambdaProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeProofV2

/-! Proof of the frozen `ShapeLiteralWindowRows`
(`Paper16AccessibilityMilestoneShapeRowsTargetsV2`; Fable D, 28 November 2026).

On the window of `exact_ShapeLiteralWindowTyping`:

* the two leaf laws are `exact_OpenShapeFrontSyntax` and
  `exact_VariableFrontKeepsNoGroundLambda` over `exact_OpenLambdaClipWindow`;
* K2 for arbitrary carriers, the reduction from the four rows and the reduction from
  `SubstitutionRows` are re-closed as in `Paper16AccessibilityMilestoneFrontRowsProofV2` and
  `Paper16AccessibilityMilestoneFrontSubstitutionProofV2` (theorems stated for arbitrary leaves
  or arbitrary windows, instantiated);
* `GroundNotLambda A c` is `exact_GroundNotLambdaOnJoinedWindow` at the exported scalar equation
  and the window-leaf law; `CarrierShapeCases` is `exact_CarrierShapeCasesOnJoinedWindow` at the
  scalar equation and the syntax-leaf law;
* the three-row reduction is the four-row reduction with `GroundNotLambda` discharged. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneShapeRowsProofV2

open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralStrictMeasuredMemoTransportProof (selectedBiAuxType)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverSelectedValidityTargets (selectedValidity)
open Paper16AccessibilityMilestoneVariableFrontSyntaxTargetsV2 (variableFrontSyntax)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (variableFrontWindow)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow NoGroundLambdaLeaf)
open Paper16AccessibilityMilestoneLambdaClipWindowOpenProofV2
  (exact_OpenLambdaClipWindow exact_VariableFrontKeepsNoGroundLambda)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (exact_OpenShapeFrontSyntax)
open Paper16AccessibilityMilestoneCarrierShapeProofV2 (exact_CarrierShapeCasesOnJoinedWindow)
open Paper16AccessibilityMilestoneGroundNotLambdaProofV2 (exact_GroundNotLambdaOnJoinedWindow)
open Paper16AccessibilityMilestoneShapeTypingProofV2 (exact_ShapeLiteralWindowTyping)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (GroundNotLambda)
open Paper16AccessibilityMilestoneTypedRowsProofV2 (exact_TypedComputabilityFromRows)
open Paper16AccessibilityMilestoneGeneralSeedLeastProofV2 (exact_GeneralSeedLeastOnJoinedWindow)
open Paper16AccessibilityMilestoneSubstitutionInductionProofV2
  (exact_TypedComputabilityFromSubstitution)
open Paper16AccessibilityMilestoneShapeRowsTargetsV2

theorem exact_ShapeLiteralWindowRows : ShapeLiteralWindowRows := by
  intro S K closed
  obtain ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
      shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards, rest⟩ :=
    exact_ShapeLiteralWindowTyping S K closed
  let Tg := selectedBiAuxType (fixed S K) T A.typeGuard
  let V := variableFrontSyntax A.typeGuard (selectedValidity V₀)
  let base := variableFrontWindow Tg (lambdaClipWindow base₀)
  have headered : HeaderedSyntaxLeaf V := exact_OpenShapeFrontSyntax A.typeGuard V₀
  have noGround : NoGroundLambdaLeaf base :=
    exact_VariableFrontKeepsNoGroundLambda Tg (lambdaClipWindow base₀)
      (exact_OpenLambdaClipWindow base₀)
  refine ⟨A, H, seed, V₀, leaves, other, base₀, T, baseM₀, L₀, X, vaFit, hFit, seedFit,
    shiftFit, depthFit, fit, raw, scalar, core, guard, leastCode, selected, guards, headered,
    noGround, fun c => ?_⟩
  obtain ⟨rules, k1, k2, typing, allTerms⟩ := rest c
  have general := exact_GeneralSeedLeastOnJoinedWindow S K (sourceWindow K) A (fixed S K) X
    base T V (namedMeasureBase baseM₀) scalar leastCode selected guards c
  have ground : GroundNotLambda A c :=
    exact_GroundNotLambdaOnJoinedWindow S K (sourceWindow K) A (fixed S K) base Tg V
      (namedMeasureBase baseM₀) scalar noGround c
  have shapes := exact_CarrierShapeCasesOnJoinedWindow S K (sourceWindow K) A (fixed S K) base Tg
    V (namedMeasureBase baseM₀) scalar headered c
  exact ⟨rules, k1, k2, typing, allTerms, general,
    fun neutralRow groundRow reductRow instanceRow =>
      allTerms (exact_TypedComputabilityFromRows S K (sourceWindow K) A L₀ _ c guard rules
        neutralRow groundRow reductRow instanceRow),
    fun P rows =>
      allTerms (exact_TypedComputabilityFromSubstitution S K (sourceWindow K) A L₀ _ c P guard
        rules rows),
    ground, shapes,
    fun neutralRow reductRow instanceRow =>
      allTerms (exact_TypedComputabilityFromRows S K (sourceWindow K) A L₀ _ c guard rules
        neutralRow ground reductRow instanceRow)⟩

#print axioms exact_ShapeLiteralWindowRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneShapeRowsProofV2
