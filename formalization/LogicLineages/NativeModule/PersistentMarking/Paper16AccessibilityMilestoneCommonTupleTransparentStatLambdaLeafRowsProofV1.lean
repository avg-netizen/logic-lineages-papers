module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatLambdaLeafRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatB8LeafRowsActualProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaReductsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsInstalledProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatLambdaLeafRowsProofV1
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatB8LeafRowsActualProofV1 (exact_TransparentStatB8LeafRowsTuple)
open Paper16AccessibilityMilestoneWrappedJoinedLambdaReductsTargetsV1 (SearchedB8Rows)
open Paper16AccessibilityMilestoneWrappedJoinedLambdaReductsProofV1 (exact_LambdaReductsFromSearchedRows)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsInstalledProofV1 (exact_OpenFAbsAbstractionInstalled)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (LambdaReducts)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatLambdaLeafRowsTargetsV1
attribute [local irreducible] programGraph constructorExt

set_option Elab.async false in
set_option maxHeartbeats 1350000 in
theorem exact_TransparentStatLambdaLeafRowsTuple : TransparentStatLambdaLeafRowsTuple := by
  intro S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,each⟩ :=
    exact_TransparentStatB8LeafRowsTuple S K closed
  refine ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,?_⟩
  intro copyBase replayBase replayLeaf fAbsBase selectBase selectedLeaf oldLeaf
  obtain ⟨leafFit,each⟩ := each
  refine ⟨leafFit,?_⟩
  intro s Pl Tg base V Va bound Pex X baseM C Q Base E L U cv i Qc leaf rawOld
  obtain ⟨tagFive,fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,copied,stat,eachA⟩ := each
  refine ⟨tagFive,fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,copied,stat,?_⟩
  have rawActual : A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar Q A.least
      (chosenH A.probes (sourceWindow K)) Qc rawOld := by
    rw [hCv,hTv,hI,hL,hP]
    exact hRaw
  intro c
  obtain ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,stepBound,stepLambda,
    push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,applicationRow,headRow,lambdaRow,
    selectedRoot,joined,downward,strict,generalStep,caseRows⟩ := eachA c
  have b8 : SearchedB8Rows A C s U c := ⟨strict,generalStep⟩
  have reducts : LambdaReducts A (packedLeastOn C E s) U c :=
    exact_LambdaReductsFromSearchedRows S K (sourceWindow K) A (packedLeastOn C E s) C s U c
      hGuard joined downward outcomeTarget targetOutcome targetTyped variableRow stepLambda b8
  refine ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,stepBound,stepLambda,
    push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,applicationRow,headRow,lambdaRow,
    selectedRoot,joined,downward,strict,generalStep,reducts,?_⟩
  intro seed extrasFuel P Co
  obtain ⟨installation,dispatch,bottom,complete⟩ := caseRows seed extrasFuel
  have abstraction := exact_OpenFAbsAbstractionInstalled S K F Decl DA R tv HV fallback
    (leafAtAuxiliary oldLeaf) Qc closed declFit headered guards A c fixedProbes hTv hCv hL hI hApp hGuard rawActual
    freshLeast freshCarrier applicationOutput ground joined reducts seed extrasFuel installation
  exact ⟨installation,dispatch,bottom,abstraction,complete⟩
#print axioms exact_TransparentStatLambdaLeafRowsTuple
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatLambdaLeafRowsProofV1
