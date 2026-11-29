module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootPathTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixPathDispatchProofV2

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootPathProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomFront)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (forwardLabelLeaf)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixPathDispatchProofV2 (exact_OpenActualRootMatrixPathDispatch)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatRootPathTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyGuardTargetsV1 (guardedTransparentCopyLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (guardedTransparentSelectLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2 (transparentStatLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf)

attribute [local irreducible] programGraph typedStrictDualRaw constructorExt lexicalFreshWindow memoFilteredLeast
  typedTermPrograms matrixColumnReport

private theorem keepsLeaf (S : Spine.Signature) (K : List Ty) (V Ann : Program 1)
    (old : Nat → Program 3) (tag : Nat) (notCopy : tag ≠ 3) (notSelect : tag ≠ 2) :
    copyFrontLeaf S K (selectFrontLeaf Ann K (guardedTransparentSelectLeaf V Ann K old)) tag = old tag := by
  simp only [copyFrontLeaf,selectFrontLeaf,guardedTransparentSelectLeaf,if_neg notCopy,if_neg notSelect]

private theorem keepsCopy (S : Spine.Signature) (K : List Ty) (V Ann Decl : Program 1)
    (old : Nat → Program 3) :
    let copied := guardedTransparentCopyLeaf S K V old
    let labels := forwardLabelLeaf V Decl (bottomFront V Ann copied)
    let ranked := statRankFrontLeaf S K (statMarkFrontLeaf Decl (statFrontLeaf (transparentStatLeaf S K V Decl labels)))
    let fabs := transparentFAbsLeaf V ranked
    copyFrontLeaf S K (selectFrontLeaf Ann K (guardedTransparentSelectLeaf V Ann K fabs)) 3 =
      copyFrontLeaf S K copied 3 := by
  intro copied labels ranked fabs
  have a : (3 : Nat) ≠ 2 := by decide
  have b : (3 : Nat) ≠ 5 := by decide
  have c : (3 : Nat) ≠ 4 := by decide
  have d : (3 : Nat) ≠ 0 := by decide
  have e : (3 : Nat) ≠ 1 := by decide
  have f : (3 : Nat) ≠ 7 := by decide
  simp only [copyFrontLeaf,selectFrontLeaf,guardedTransparentSelectLeaf,if_true,if_pos rfl,if_neg a,
    fabs,transparentFAbsLeaf,if_neg b,ranked,statRankFrontLeaf,statMarkFrontLeaf,statFrontLeaf,transparentStatLeaf,if_neg c,
    labels,forwardLabelLeaf,if_neg d,if_neg e,bottomFront,if_neg f]

set_option Elab.async false in
set_option maxHeartbeats 200000 in
theorem exact_OpenActualTransparentStatRootPathDispatch : OpenActualTransparentStatRootPathDispatch := by
  intro S K A F Decl DA R TV HV fallback originLeaf s P Tg base V Va Ann H M Pex X
    baseM C Q Base L U cv i Qc copyOrigin copyBase replayBase replayLeaf selectOrigin leaves leaf old
    declaration headers ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot
  have mark : leaves 0 = forwardLabelLeaf Va Decl selectOrigin 0 := by
    have a : (0 : Nat) ≠ 5 := by decide
    have b : (0 : Nat) ≠ 4 := by decide
    rw [show leaves 0 = selectOrigin 0 from keepsLeaf S K Va Ann selectOrigin 0 (by decide) (by decide)]
    simp only [selectOrigin,transparentFAbsLeaf,if_neg a,replayLeaf,statRankFrontLeaf,statMarkFrontLeaf,
      statFrontLeaf,transparentStatLeaf,if_neg b,replayBase,forwardLabelLeaf,if_true,if_pos rfl]
  have lower : leaves 1 = forwardLabelLeaf Va Decl selectOrigin 1 := by
    have a : (1 : Nat) ≠ 5 := by decide
    have b : (1 : Nat) ≠ 4 := by decide
    have c : (1 : Nat) ≠ 0 := by decide
    rw [show leaves 1 = selectOrigin 1 from keepsLeaf S K Va Ann selectOrigin 1 (by decide) (by decide)]
    simp only [selectOrigin,transparentFAbsLeaf,if_neg a,replayLeaf,statRankFrontLeaf,statMarkFrontLeaf,
      statFrontLeaf,transparentStatLeaf,if_neg b,replayBase,forwardLabelLeaf,if_neg c,if_true,if_pos rfl]
  have copy : leaves 3 = copyFrontLeaf S K (guardedTransparentCopyLeaf S K Va copyOrigin) 3 :=
    keepsCopy S K Va Ann Decl copyOrigin
  have fabs : leaves 5 = transparentFAbsLeaf Va selectOrigin 5 := by
    rw [show leaves 5 = selectOrigin 5 from keepsLeaf S K Va Ann selectOrigin 5 (by decide) (by decide)]
    simp only [selectOrigin,transparentFAbsLeaf,if_true,if_pos rfl]
  have bottom : leaves 7 = bottomFront Va Ann selectOrigin 7 := by
    have a : (7 : Nat) ≠ 5 := by decide
    have b : (7 : Nat) ≠ 4 := by decide
    have c : (7 : Nat) ≠ 0 := by decide
    have d : (7 : Nat) ≠ 1 := by decide
    rw [show leaves 7 = selectOrigin 7 from keepsLeaf S K Va Ann selectOrigin 7 (by decide) (by decide)]
    simp only [selectOrigin,transparentFAbsLeaf,if_neg a,replayLeaf,statRankFrontLeaf,statMarkFrontLeaf,
      statFrontLeaf,transparentStatLeaf,if_neg b,replayBase,forwardLabelLeaf,if_neg c,if_neg d,bottomFront,if_true,if_pos rfl]
  intro fuel strict α Γ arg depth src dst ty q w r left right goal B mode tape isRoot useRaw useStat
  exact exact_OpenActualRootMatrixPathDispatch S K A F Decl DA R TV HV fallback copyOrigin selectOrigin
    declaration headers mark lower copy fabs bottom ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot
    fuel strict α Γ arg depth src dst ty q w r left right goal mode tape isRoot useRaw useStat

#print axioms exact_OpenActualTransparentStatRootPathDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootPathProofV1
