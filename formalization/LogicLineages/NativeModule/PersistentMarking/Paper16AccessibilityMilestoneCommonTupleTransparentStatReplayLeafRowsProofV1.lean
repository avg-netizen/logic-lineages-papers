module
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatNumericProofV1

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatReplayLeafRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsReplayCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkLeafNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRankNumericProofV1

/-! Frozen target SHA-256 recorded in root/FROZEN.json. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatReplayLeafRowsProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomFront)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontNumericProofV1 (exact_BottomFrontFit)
open Paper16AccessibilityMilestoneCommonTupleFAbsReplayCoreProofV1 (exact_OpenFAbsReplayCore)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatReplayLeafRowsTargetsV1
open Paper16AccessibilityMilestoneCommonTupleLeafRecipeTargetsV5 (RecipePreserves)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (forwardLabelLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkLeafNumericProofV1 (exact_OriginalMarkLowerLeafFit)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1 (guardedTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyNumericProofV1 (exact_GuardedTransparentCopyLeafFit)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsNumericProofV1 (exact_TransparentFAbsLeafFit)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2 (transparentStatLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatNumericProofV1 (exact_TransparentStatLeafFit)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontProofV1 (exact_StatFrontLeafFit)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankNumericProofV1 (exact_StatRankFrontLeafFit)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskNumericProofV1 (exact_StatMarkFrontLeafFit)

theorem exact_TransparentStatReplayLeafRowsTuple : TransparentStatReplayLeafRowsTuple := by
  let prior (S : Spine.Signature) (K : List Ty) (Ann Decl V : Program 1)
      (old : Nat → Program 3) : Nat → Program 3 :=
    let copy := guardedTransparentCopyLeaf S K V old
    let labels := forwardLabelLeaf V Decl (bottomFront V Ann copy)
    statRankFrontLeaf S K (statMarkFrontLeaf Decl (statFrontLeaf (transparentStatLeaf S K V Decl labels)))
  let inner (S : Spine.Signature) (K : List Ty) (Ann Decl V : Program 1) (old : Nat → Program 3) :=
    transparentFAbsLeaf V (prior S K Ann Decl V old)
  have preserves : RecipePreserves inner := by
    intro T types Ann Decl V old rules annotation declaration syntaxFit oldFit
    have copyFit := exact_GuardedTransparentCopyLeafFit T types V old syntaxFit oldFit
    let copy := guardedTransparentCopyLeaf T types V old
    let labels := bottomFront V Ann copy
    have bottomFit := exact_BottomFrontFit V Ann syntaxFit annotation T.entries (fixed T types).window.2 copy copyFit
    have labelFit := exact_OriginalMarkLowerLeafFit rules V Decl labels rfl rfl syntaxFit declaration bottomFit
    have transparentFit := exact_TransparentStatLeafFit T types V Decl _ syntaxFit declaration labelFit
    have statFit := exact_StatFrontLeafFit T types _ transparentFit
    have statMarkFit := exact_StatMarkFrontLeafFit T types Decl _ declaration statFit
    have statRankFit := exact_StatRankFrontLeafFit T types _ statMarkFit
    exact exact_TransparentFAbsLeafFit T.entries (fixed T types).window.2 V _ syntaxFit statRankFit
  exact exact_OpenFAbsReplayCore inner prior preserves (fun _ _ _ _ _ _ => rfl)

#print axioms exact_TransparentStatReplayLeafRowsTuple

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatReplayLeafRowsProofV1
