module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRootLeafRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRankReplayLeafRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRootProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRecipeRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1

/-! Frozen c995fef4924afc65445e68d452a3d09fe2418a0b8d27a8a57ee1c0aeb06544bc.
Preserve the same actual tuple and add the original StatRootAt field. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRootLeafRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalControlGraph (programGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3 (bottomFront)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (forwardLabelLeaf)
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
open Paper16AccessibilityMilestoneCommonTupleStatRankReplayLeafRowsProofV1 (exact_StatRankReplayLeafRowsTuple)
open Paper16AccessibilityMilestoneCommonTupleStatRootLeafRowsTargetsV1
attribute [local irreducible] programGraph

set_option Elab.async false in
set_option maxHeartbeats 1200000 in
theorem exact_StatRootLeafRowsTuple : StatRootLeafRowsTuple := by
  intro S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,each⟩ :=
    exact_StatRankReplayLeafRowsTuple S K closed
  refine ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,?_⟩
  intro copyBase replayBase replayLeaf fAbsBase selectBase selectedLeaf oldLeaf
  obtain ⟨leafFit,each⟩ := each
  refine ⟨leafFit,?_⟩
  intro s Pl Tg base V Va bound Pex X baseM C Q Base E L U cv i Qc leaf rawOld
  obtain ⟨tagFive,fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,copied,eachA⟩ := each
  have stat : ∀ B : Positive (Fin 1), StatRootAt B rawOld A.raw leaf := by
    intro B
    rw [hRaw]
    exact Paper16AccessibilityMilestoneCommonTupleStatRecipeRootProofV1.exact_OpenStatRecipeRoot
      S K F Decl DA R tv HV fallback (bottomFront Va (annType F Decl) copyBase)
      (chosenH (literalInputs i L seedPlaced) (sourceWindow K)) declFit headered tvFit guards B
  exact ⟨tagFive,fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,copied,stat,eachA⟩
#print axioms exact_StatRootLeafRowsTuple
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRootLeafRowsProofV1
