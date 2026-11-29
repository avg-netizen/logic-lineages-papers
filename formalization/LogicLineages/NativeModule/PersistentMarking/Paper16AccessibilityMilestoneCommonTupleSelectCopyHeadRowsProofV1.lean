module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArrowTypingInstallProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArrowTypingProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAnnotationRecipeHeadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFreshApplicationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyFrontProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedCopyRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectFrontProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedTypingTargetsV1

/-! Frozen target SHA-256 fd2ebca4f1efa980dec934c95029d05c48fce123c345ef83695df60f615a21d7. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalSparseApplicationFrontend (applicationCore)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneArrowTypingInstallProofV2 (exact_StackedLiteralProbeReports)
open Paper16AccessibilityMilestoneArrowTypingProofV2 (exact_StoredTypingFromReports)
open Paper16AccessibilityMilestoneArrowTypingTargetsV2 (ApplicationResultCarrier)
open Paper16AccessibilityMilestoneCommonTupleAnnotationRecipeHeadProofV1 (exact_RecipeHeadRowsTuple)
open Paper16AccessibilityMilestoneCommonTupleCopyHeadRowsTargetsV2 (CopyRootAt)
open Paper16AccessibilityMilestoneCommonTupleLeafRecipeTargetsV4 (RecipePreserves)
open Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsTargetsV1
open Paper16AccessibilityMilestoneFreshApplicationProofV2 (exact_FreshApplicationFromLeast)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontProofV1 (exact_CopyFrontLeafFit)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyRootProofV1 (exact_OpenCommonCopyReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontProofV1 (exact_SelectFrontLeafFit)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectRootProofV1 (exact_OpenCommonSelectReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedTypingTargetsV1 (literalInputs)

set_option maxHeartbeats 1250000 in
theorem exact_SelectCopyHeadRowsTuple : SelectCopyHeadRowsTuple := by
  intro S K closed
  let recipe (T : Spine.Signature) (types : List Ty) (Ann : Program 1)
      (old : Nat → Program 3) : Nat → Program 3 :=
    copyFrontLeaf T types (selectFrontLeaf Ann types old)
  have preserves : RecipePreserves recipe := by
    intro T types Ann old rules annotation oldFit
    exact exact_CopyFrontLeafFit T types (selectFrontLeaf Ann types old)
      (exact_SelectFrontLeafFit T types Ann old annotation oldFit)
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,each⟩ :=
    exact_RecipeHeadRowsTuple recipe preserves S K closed
  refine ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,?_⟩
  intro selectedLeaf oldLeaf
  obtain ⟨leafFit,each⟩ := each
  refine ⟨leafFit,?_⟩
  intro s Pl Tg base V Va bound Pex X baseM C Q Base E L U cv i Qc leaf rawOld
  obtain ⟨fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,eachA⟩ := each
  have copied : CopyRootAt rawOld A.raw := by
    rw [hRaw]
    exact exact_OpenCommonCopyReattachment S K F Decl DA R tv HV fallback selectedLeaf
      (chosenH (literalInputs i L seedPlaced) (sourceWindow K)) declFit headered
  refine ⟨fit,observed,lambdas,atoms,classTransport,vaFit,uFit,coveredFit,sealedFit,qFit,lFit,
    reverse,ends,stable,selected,guards,fresh,headered,noGround,stored0,stored1,stored3,
    seedPlaced,placedApp,A,rawFit,hP,fixedProbes,hTv,hCv,hRaw,hL,hI,hApp,hGuard,copied,?_⟩
  intro c
  obtain ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,
    stepBound,stepLambda,push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,
    applicationRow,headRow,caseRows⟩ := eachA c
  have scalarEq : A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least)
      (finiteCodes (sourceWindow K)) := by
    rw [hTv,hCv,hL]
    exact hI
  have appEq : A.application = applicationCore A.least := by
    rw [hL]
    exact hApp
  have resultCarrier : ApplicationResultCarrier A c := by
    intro α Γ fn arg out applied
    rw [hGuard] at applied
    exact (applicationOutput α Γ fn arg out applied).1
  have probes := exact_StackedLiteralProbeReports S K A Q scalarEq appEq c resultCarrier
  rw [fixedProbes] at probes
  have stored := exact_StoredTypingFromReports A c probes
    (exact_FreshApplicationFromLeast S K (sourceWindow K) A hGuard c freshCarrier freshLeast)
  have selectedRoot : SelectRootAt A c rawOld := by
    apply exact_OpenCommonSelectReattachment S K F Decl DA R tv HV fallback (leafAtAuxiliary originLeaf)
      closed declFit headered guards A c hI _ stored
    rw [hP]
    exact hRaw
  exact ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,
    stepBound,stepLambda,push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,
    applicationRow,headRow,selectedRoot,caseRows⟩

#print axioms exact_SelectCopyHeadRowsTuple

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSelectCopyHeadRowsProofV1
