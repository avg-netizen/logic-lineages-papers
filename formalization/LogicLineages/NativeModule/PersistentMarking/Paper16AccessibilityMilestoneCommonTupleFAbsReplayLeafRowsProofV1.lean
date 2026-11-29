module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsReplayLeafRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsReplayCoreProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkLeafNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatFrontProofV1

/-! Frozen target SHA-256 `5d20f7eeddaa37cfe8cfaec08314c25d5c90952da7b094c96a20a5c96729753f`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsReplayLeafRowsProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomFront)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontNumericProofV1 (exact_BottomFrontFit)
open Paper16AccessibilityMilestoneCommonTupleFAbsReplayCoreProofV1 (exact_OpenFAbsReplayCore)
open Paper16AccessibilityMilestoneCommonTupleFAbsReplayLeafRowsTargetsV1
open Paper16AccessibilityMilestoneCommonTupleLeafRecipeTargetsV5 (RecipePreserves)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (forwardLabelLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkLeafNumericProofV1 (exact_OriginalMarkLowerLeafFit)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1 (guardedTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyNumericProofV1 (exact_GuardedTransparentCopyLeafFit)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsNumericProofV1 (exact_TransparentFAbsLeafFit)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontProofV1 (exact_StatFrontLeafFit)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskNumericProofV1 (exact_StatMarkFrontLeafFit)

theorem exact_FAbsReplayLeafRowsTuple : FAbsReplayLeafRowsTuple := by
  let prior (S : Spine.Signature) (K : List Ty) (Ann Decl V : Program 1)
      (old : Nat → Program 3) : Nat → Program 3 :=
    let copy := guardedTransparentCopyLeaf S K V old
    let labels := forwardLabelLeaf V Decl (bottomFront V Ann copy)
    statMarkFrontLeaf Decl (statFrontLeaf labels)
  let inner (S : Spine.Signature) (K : List Ty) (Ann Decl V : Program 1) (old : Nat → Program 3) :=
    transparentFAbsLeaf V (prior S K Ann Decl V old)
  have preserves : RecipePreserves inner := by
    intro T types Ann Decl V old rules annotation declaration syntaxFit oldFit
    have copyFit := exact_GuardedTransparentCopyLeafFit T types V old syntaxFit oldFit
    let copy := guardedTransparentCopyLeaf T types V old
    let labels := bottomFront V Ann copy
    have bottomFit := exact_BottomFrontFit V Ann syntaxFit annotation T.entries (fixed T types).window.2 copy copyFit
    have labelFit := exact_OriginalMarkLowerLeafFit rules V Decl labels rfl rfl syntaxFit declaration bottomFit
    have statFit := exact_StatFrontLeafFit T types _ labelFit
    have statMarkFit := exact_StatMarkFrontLeafFit T types Decl _ declaration statFit
    exact exact_TransparentFAbsLeafFit T.entries (fixed T types).window.2 V _ syntaxFit statMarkFit
  exact exact_OpenFAbsReplayCore inner prior preserves (fun _ _ _ _ _ _ => rfl)

#print axioms exact_FAbsReplayLeafRowsTuple

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFAbsReplayLeafRowsProofV1
