module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootLeafRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatReplayLeafRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRootProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRecipeRootProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1

/-! Frozen target recorded in root/FROZEN.json.
Preserve the same actual tuple and add the original StatRootAt field. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootLeafRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalControlGraph (programGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomFront)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (forwardLabelLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2 (transparentStatLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (guardedTransparentSelectLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedTypingTargetsV1 (literalInputs)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2 (StatRootAt)
open Paper16AccessibilityMilestoneWrappedJoinedStatRootTargetsV2 (StatPhysicalLeafRead)
open Paper16AccessibilityMilestoneWrappedJoinedStatRootProofV2 (exact_OpenCommonStatReattachment)
open Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1 (exact_OpenStatRankLeafThroughHead)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatReplayLeafRowsProofV1 (exact_TransparentStatReplayLeafRowsTuple)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatRootLeafRowsTargetsV1
attribute [local irreducible] programGraph

set_option Elab.async false in
set_option maxHeartbeats 1200000 in
theorem exact_TransparentStatRootLeafRowsTuple : TransparentStatRootLeafRowsTuple := by
  intro S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,each⟩ :=
    exact_TransparentStatReplayLeafRowsTuple S K closed
  refine ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,?_⟩
  intro copyBase replayBase replayLeaf fAbsBase selectBase selectedLeaf oldLeaf
  obtain ⟨leafFit,each⟩ := each
  refine ⟨leafFit,?_⟩
  intro s Pl Tg base V Va bound Pex X baseM C Q Base E L U cv i Qc leaf rawOld
  obtain ⟨tagFive,fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,copied,eachA⟩ := each
  let origin := transparentStatLeaf S K Va Decl replayBase
  have ownMark : origin 0 = forwardLabelLeaf Va Decl origin 0 := by
    change transparentStatLeaf S K Va Decl
      (forwardLabelLeaf Va Decl (bottomFront Va (annType F Decl) copyBase)) 0 =
        forwardLabelLeaf Va Decl origin 0
    simp only [transparentStatLeaf,if_neg (show (0 : Nat) ≠ 4 by decide),
      forwardLabelLeaf,if_pos rfl,ite_true]
  have ownLower : origin 1 = forwardLabelLeaf Va Decl origin 1 := by
    change transparentStatLeaf S K Va Decl
      (forwardLabelLeaf Va Decl (bottomFront Va (annType F Decl) copyBase)) 1 =
        forwardLabelLeaf Va Decl origin 1
    simp only [transparentStatLeaf,if_neg (show (1 : Nat) ≠ 4 by decide),
      forwardLabelLeaf,if_neg (show (1 : Nat) ≠ 0 by decide),if_pos rfl,ite_true]
  have stat : ∀ B : Positive (Fin 1), StatRootAt B rawOld A.raw leaf := by
    intro B
    rw [hRaw]
    exact Paper16AccessibilityMilestoneCommonTupleStatRecipeRootProofV2.exact_OpenStatRecipeRoot
      S K F Decl DA R tv HV fallback origin
      (chosenH (literalInputs i L seedPlaced) (sourceWindow K)) declFit headered tvFit guards ownMark ownLower B
  exact ⟨tagFive,fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,copied,stat,eachA⟩
#print axioms exact_TransparentStatRootLeafRowsTuple
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootLeafRowsProofV1
