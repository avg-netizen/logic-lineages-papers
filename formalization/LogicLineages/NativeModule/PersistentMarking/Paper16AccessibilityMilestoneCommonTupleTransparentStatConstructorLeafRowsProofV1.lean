module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatConstructorLeafRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatLambdaLeafRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextActualCaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualBoundedContextWitnessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualFiveRootsProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatConstructorLeafRowsProofV1
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatLambdaLeafRowsProofV1 (exact_TransparentStatLambdaLeafRowsTuple)
open Paper16AccessibilityMilestoneCommonTupleContextActualCaseProofV1 (exact_OriginalActualContextualCaseFromBounded)
open Paper16AccessibilityMilestoneSharedExchangeActualBoundedContextWitnessProofV1 (exact_OpenActualBoundedContextWitness)
open Paper16AccessibilityMilestoneSharedExchangeActualFiveRootsProofV1 (exact_OpenActualFiveRoots)
open Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsTargetsV1 (SelectRootAt)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatConstructorLeafRowsTargetsV1
attribute [local irreducible] programGraph constructorExt

set_option Elab.async false in
set_option maxHeartbeats 1600000 in
theorem exact_TransparentStatConstructorLeafRowsTuple : TransparentStatConstructorLeafRowsTuple := by
  intro S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,each⟩ :=
    exact_TransparentStatLambdaLeafRowsTuple S K closed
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
  have selectedRoots : ∀ fuel, SelectRootAt A fuel rawOld := by
    intro fuel
    obtain ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,stepBound,stepLambda,
      push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,applicationRow,headRow,lambdaRow,
      selectedRoot,joined,downward,strict,generalStep,reducts,caseRows⟩ := eachA fuel
    exact selectedRoot
  have statRoots := fun fuel => stat (sourceBody A.presentation fuel)
  have boundedFamily := exact_OpenActualBoundedContextWitness S K A F Decl DA R tv HV fallback originLeaf
    declFit headered hCv hTv hL hI rawActual copied selectedRoots statRoots
  have rootsFamily := exact_OpenActualFiveRoots S K A F Decl DA R tv HV fallback originLeaf
    declFit headered hCv hTv hL hI rawActual copied selectedRoots statRoots
  intro c
  obtain ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,stepBound,stepLambda,
    push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,applicationRow,headRow,lambdaRow,
    selectedRoot,joined,downward,strict,generalStep,reducts,caseRows⟩ := eachA c
  refine ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,stepBound,stepLambda,
    push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,applicationRow,headRow,lambdaRow,
    selectedRoot,joined,downward,strict,generalStep,reducts,?_,caseRows⟩
  intro seed P Co
  obtain ⟨installation,dispatch,bottom,abstraction,complete⟩ := caseRows seed (statPairFuel C s K)
  have contextual := exact_OriginalActualContextualCaseFromBounded S K F Decl DA R tv HV fallback
    leaf Qc A c P Co hL hTv hCv hI rawActual declFit headered guards ends stable selected (rootsFamily c)
    (by rfl) installation.base installation.extras (boundedFamily c).2 typing downward installation
  exact ⟨contextual,complete joined downward abstraction contextual⟩

#print axioms exact_TransparentStatConstructorLeafRowsTuple
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatConstructorLeafRowsProofV1
