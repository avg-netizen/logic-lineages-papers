module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInstalledBodyTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyInversionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyReattachProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkRootProofV1

/-! Frozen target SHA-256 7574b2f53679554cec02262e976faa17b0d93d2336433c10903bb952b014ee00. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInstalledBodyProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (finiteTypeProgram)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneWrappedJoinedBodyInversionProofV1 (exact_NeutralInversionFromBodyChildReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachProofV1
  (exact_LocalRootsFromSelectCopyAt exact_ChildReattachFromFiveRootsAt)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2 (ChildRawReattachmentAt FiveLocalRootReattachmentsAt)
open Paper16AccessibilityMilestoneWrappedJoinedInstalledBodyTargetsV3
open Paper16AccessibilityMilestoneWrappedJoinedLowerRootProofV1 (exact_OpenCommonLowerReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedMarkRootProofV1 (exact_OpenCommonMarkReattachment)

set_option maxHeartbeats 950000 in
theorem exact_OpenInstalledConstructorChildReattachment : OpenInstalledConstructorChildReattachment := by
  intro S K F Decl DA R TV HV fallback oldLeaf s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    selectedLeaf combined leaf old decl headers A fuel B Hraw wrapped rawEq select copy stat
  let other := lambdaFallback (headOther (typedConstructorFrames (annType F Decl)))
  have rootRows := exact_LocalRootsFromSelectCopyAt S K A fuel old leaf
    (by
      intro α Γ ctx ty q w r label packed inherited
      rw [rawEq]
      exact exact_OpenCommonMarkReattachment S K F Decl DA R TV HV fallback combined Hraw decl headers
        B α Γ ctx ty q w r label packed inherited)
    (by
      intro α Γ ctx ty q w r packed inherited
      rw [rawEq]
      exact exact_OpenCommonLowerReattachment S K F Decl DA R TV HV fallback combined Hraw decl headers
        B α Γ ctx ty q w r packed inherited)
    select copy stat
  have fixed : FiveLocalRootReattachmentsAt B old wrapped leaf := by
    rw [← rawEq]
    exact rootRows
  rw [rawEq]
  exact exact_ChildReattachFromFiveRootsAt S K C s leaf other base base Tg Va Tg cv TV i Q L Hraw Qc B fixed

set_option maxHeartbeats 1050000 in
theorem exact_OpenInstalledConstructorNeutralInversion : OpenInstalledConstructorNeutralInversion := by
  intro S K F Decl DA R TV HV fallback oldLeaf s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    selectedLeaf combined leaf old decl headers ranks A fuel B Hraw wrapped rawEq scalarEq leastEq contextEq typeEq
    select copy stat
  let other := lambdaFallback (headOther (typedConstructorFrames (annType F Decl)))
  have child := exact_OpenInstalledConstructorChildReattachment S K F Decl DA R TV HV fallback oldLeaf
    decl headers A fuel rawEq select copy stat
  change ChildRawReattachmentAt B old A.raw at child
  have oldEq : old = selectedJoinedRaw s base Tg V TV baseM leaf other := by
    unfold old typedStrictDualRaw
    rfl
  obtain ⟨reverse,ends,stable,reports⟩ := exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback
  apply exact_NeutralInversionFromBodyChildReattachment S K (sourceWindow K) A s X base (finiteTypeProgram s TV)
    V baseM leaf other Q Qc
  · rw [contextEq,typeEq,scalarEq,leastEq,← oldEq]
    exact rawEq
  · simpa only [typeEq] using leastEq
  · rw [contextEq,typeEq,leastEq]
    exact scalarEq
  · simpa only [typeEq] using reverse
  · simpa only [typeEq] using ends
  · simpa only [typeEq] using stable
  · simpa only [typeEq] using reports
  · simpa only [typeEq] using ranks
  · rw [typeEq,← oldEq]
    exact child

#print axioms exact_OpenInstalledConstructorChildReattachment
#print axioms exact_OpenInstalledConstructorNeutralInversion

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedInstalledBodyProofV1
