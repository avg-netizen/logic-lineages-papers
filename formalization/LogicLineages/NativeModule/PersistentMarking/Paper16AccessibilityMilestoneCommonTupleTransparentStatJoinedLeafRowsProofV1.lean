module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatJoinedLeafRowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootLeafRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInstalledRulesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInstalledBodyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierMatchingProofV2

/-! Frozen target recorded in root/FROZEN.json.
Retain the actual same A and add genuine JoinedAt and carrier downward closure. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatJoinedLeafRowsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalControlGraph
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1 (fAbsClosedFrontLeaf)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1 (labelFrontLeaf)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt windowApp)
open Paper16AccessibilityMilestoneCarrierDownwardTargetsV2 (CarrierDownward)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2 (ChildRawReattachmentAt)
open Paper16AccessibilityMilestoneWrappedJoinedInstalledBodyProofV1 (exact_OpenInstalledConstructorChildReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedInstalledRulesProofV1 (exact_JoinedAtFromBodyChildReattachment)
open Paper16AccessibilityMilestoneCarrierMatchingProofV2 (exact_CarrierDownwardFromSeedLeast)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatRootLeafRowsProofV1 (exact_TransparentStatRootLeafRowsTuple)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatJoinedLeafRowsTargetsV1
attribute [local irreducible] programGraph constructorExt

set_option Elab.async false in
set_option maxHeartbeats 1250000 in
theorem exact_TransparentStatJoinedLeafRowsTuple : TransparentStatJoinedLeafRowsTuple := by
  intro S K closed
  obtain ⟨tv,HV,F,Decl,DA,R,fallback,originLeaf,tvFit,hvFit,declFit,annFit,fallbackFit,originFit,each⟩ :=
    exact_TransparentStatRootLeafRowsTuple S K closed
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
  intro c
  obtain ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,stepBound,stepLambda,
    push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,applicationRow,headRow,lambdaRow,
    selectedRoot,caseRows⟩ := eachA c
  have rawProbes : A.raw = constructorExt S K C cv tv i Q L (chosenH A.probes (sourceWindow K)) Qc rawOld := by
    rw [hP]
    exact hRaw
  have child := exact_OpenInstalledConstructorChildReattachment S K F Decl DA R tv HV fallback selectBase
    declFit headered A c rawProbes selectedRoot copied (stat _)
  let decorated := headFrontLeaf (fAbsClosedFrontLeaf Va (labelFrontLeaf (leafAtAuxiliary oldLeaf)))
  let other := lambdaFallback (headOther (typedConstructorFrames (annType F Decl)))
  have rawActual : A.raw = constructorExt S K C A.contextGuard tv A.scalar Q A.least
      (chosenH A.probes (sourceWindow K)) Qc rawOld := by
    rw [hCv,hI,hL,hP]
    exact hRaw
  have scalarActual : A.scalar = finiteScalar (addressScalar A.contextGuard tv Q A.least)
      (finiteCodes (sourceWindow K)) := by
    rw [hCv,hL]
    exact hI
  have probeActual : A.probes.applicationGuard = windowApp A := hGuard
  have joiner := exact_JoinedAtFromBodyChildReattachment S K (sourceWindow K) A s X base U
    (finiteTypeProgram s tv) V baseM decorated other Q Qc
  simp only [hTv] at joiner
  have joined : JoinedAt A (packedLeastOn C E s) U c :=
    joiner rawActual hL scalarActual reverse ends stable selected guards probeActual c child forward applicationOutput
  have downward : CarrierDownward A c :=
    exact_CarrierDownwardFromSeedLeast S K (sourceWindow K) A (packedLeastOn C E s) U c joined general
  exact ⟨shape,ground,general,freshLeast,freshCarrier,applicationOutput,typing,stepBound,stepLambda,
    push,targetTyped,variableRow,forward,targetOutcome,outcomeTarget,applicationRow,headRow,lambdaRow,
    selectedRoot,joined,downward,caseRows⟩
#print axioms exact_TransparentStatJoinedLeafRowsTuple
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatJoinedLeafRowsProofV1
