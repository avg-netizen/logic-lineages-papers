module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatB8LeafRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatJoinedLeafRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictVariableStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeGeneralInstanceStepProofV1

/-! Frozen target SHA-256 `03b5009bf17a09db8354e54ac45a1f889240979799c45bf25742915b02b4cdb8`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatB8LeafRowsProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeTargetsV1 (SearchedTargetOutcome)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (searchedBeta)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatJoinedLeafRowsProofV1 (exact_TransparentStatJoinedLeafRowsTuple)
open Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsTargetsV1 (SelectRootAt)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeGeneralInstanceStepProofV1 (exact_OpenGeneralInstanceStepFromReplay)
open Paper16AccessibilityMilestoneSharedExchangeGeneralInstanceStepTargetsV1 (GeneralInstanceStepAt)
open Paper16AccessibilityMilestoneSharedExchangeStrictVariableStepProofV1 (exact_OpenStrictVariableStepFromReplay)
open Paper16AccessibilityMilestoneSharedExchangeStrictVariableStepTargetsV4 (StrictVariableStepAt)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatB8LeafRowsTargetsV1
open Paper16AccessibilityMilestoneTargetsV2 (CarrierTypingCases)

attribute [local irreducible] programGraph constructorExt

set_option Elab.async false in
set_option maxHeartbeats 1350000 in
theorem exact_TransparentStatB8FromReplay : TransparentStatB8FromReplay := by
  intro replay S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,each⟩ :=
    exact_TransparentStatJoinedLeafRowsTuple S K closed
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
  have actualInputs (c : Nat) :
      CarrierTypingCases A c ∧ SearchedTargetOutcome A (packedLeastOn C E s) C s U c ∧ SelectRootAt A c rawOld := by
    obtain ⟨_,_,_,_,_,_,typing,_,_,_,_,_,_,targetOutcome,_,_,_,_,selectedRoot,_,_,_⟩ := eachA c
    exact ⟨typing,targetOutcome,selectedRoot⟩
  have rawActual : A.raw = constructorExt S K C A.contextGuard A.typeGuard A.scalar Q A.least
      (chosenH A.probes (sourceWindow K)) Qc rawOld := by
    rw [hCv,hTv,hI,hL,hP]
    exact hRaw
  intro c
  obtain ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,stepBound,stepLambda,
    push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,applicationRow,headRow,lambdaRow,
    selectedRoot,joined,downward,caseRows⟩ := eachA c
  have strict : StrictVariableStepAt A (searchedBeta A C s U) c :=
    exact_OpenStrictVariableStepFromReplay replay S K A F Decl DA R tv HV fallback originLeaf
      declFit headered hCv hTv hL hI rawActual copied
      (fun fuel => (actualInputs fuel).2.2) (fun fuel => stat (sourceBody A.presentation fuel))
      guards (fun fuel => (actualInputs fuel).2.1) c
  have generalStep : GeneralInstanceStepAt A (searchedBeta A C s U) c :=
    exact_OpenGeneralInstanceStepFromReplay replay S K A F Decl DA R tv HV fallback originLeaf
      declFit headered hCv hTv hL hI rawActual copied
      (fun fuel => (actualInputs fuel).2.2) (fun fuel => stat (sourceBody A.presentation fuel))
      guards (fun fuel => (actualInputs fuel).1) (fun fuel => (actualInputs fuel).2.1) c
  exact ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,stepBound,stepLambda,
    push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,applicationRow,headRow,lambdaRow,
    selectedRoot,joined,downward,strict,generalStep,caseRows⟩

#print axioms exact_TransparentStatB8FromReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentStatB8LeafRowsProofV1
