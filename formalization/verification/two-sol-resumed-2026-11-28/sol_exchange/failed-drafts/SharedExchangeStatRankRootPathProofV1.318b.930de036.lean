module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankRootPathTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixPathDispatchProofV2

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankRootPathProofV1

open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomFront)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (forwardLabelLeaf)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixPathDispatchProofV2 (exact_OpenActualRootMatrixPathDispatch)
open Paper16AccessibilityMilestoneSharedExchangeStatRankRootPathTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1 (guardedTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)

set_option Elab.async false in
set_option maxHeartbeats 200000 in
theorem exact_OpenActualStatRankRootPathDispatch : OpenActualStatRankRootPathDispatch := by
  intro S K A F Decl DA R TV HV fallback originLeaf s P Tg base V Va Ann H M Pex X
    baseM C Q Base L U cv i Qc copyOrigin copyBase replayBase replayLeaf selectOrigin leaves leaf old
    declaration headers ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot
  have mark : leaves 0 = forwardLabelLeaf Va Decl selectOrigin 0 := rfl
  have lower : leaves 1 = forwardLabelLeaf Va Decl selectOrigin 1 := rfl
  have copy : leaves 3 = copyFrontLeaf S K (guardedTransparentCopyLeaf S K Va copyOrigin) 3 := rfl
  have fabs : leaves 5 = transparentFAbsLeaf Va selectOrigin 5 := rfl
  have bottom : leaves 7 = bottomFront Va Ann selectOrigin 7 := rfl
  exact exact_OpenActualRootMatrixPathDispatch S K A F Decl DA R TV HV fallback copyOrigin selectOrigin
    declaration headers mark lower copy fabs bottom ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot

#print axioms exact_OpenActualStatRankRootPathDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankRootPathProofV1
