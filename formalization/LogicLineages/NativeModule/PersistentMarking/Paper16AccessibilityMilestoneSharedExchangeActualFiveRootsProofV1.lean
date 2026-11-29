module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualFiveRootsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyReattachProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMarkRootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLowerRootProofV1

/-! Frozen target SHA-256 `0007cc035d6ea67a1e131c877895de68edbb373e70dd6db97ae2c55307dabdaf`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualFiveRootsProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.SourcePresentation (sourceBody)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeActualFiveRootsTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachProofV1 (exact_LocalRootsFromSelectCopyAt)
open Paper16AccessibilityMilestoneWrappedJoinedMarkRootProofV1 (exact_OpenCommonMarkReattachment)
open Paper16AccessibilityMilestoneWrappedJoinedLowerRootProofV1 (exact_OpenCommonLowerReattachment)

attribute [local irreducible] constructorExt

set_option Elab.async false in
set_option maxHeartbeats 520000 in
theorem exact_OpenActualFiveRoots : OpenActualFiveRoots := by
  intro S K A F Decl DA R TV HV fallback origin s P Tg base V Va Ann H M Pex X baseM C Q Base
    L U cv i Qc copyOrigin copyBase replayBase replayLeaf selectOrigin leaves leaf old
    decl headers ctxEq typeEq leastEq scalarEq rawEq copy select stat fuel
  let B := sourceBody A.presentation fuel
  let lift := chosenH A.probes (sourceWindow K)
  have rawActual : A.raw = constructorExt S K C cv TV i Q L lift Qc old := by
    simpa only [ctxEq,typeEq,leastEq,scalarEq,lift] using rawEq
  exact exact_LocalRootsFromSelectCopyAt S K A fuel old leaf
    (by
      intro α Γ ctx ty q w r label shaped inherited
      rw [rawActual]
      exact exact_OpenCommonMarkReattachment S K F Decl DA R TV HV fallback leaves lift decl headers
        B α Γ ctx ty q w r label shaped inherited)
    (by
      intro α Γ ctx ty q w r shaped inherited
      rw [rawActual]
      exact exact_OpenCommonLowerReattachment S K F Decl DA R TV HV fallback leaves lift decl headers
        B α Γ ctx ty q w r shaped inherited)
    (select fuel) copy (stat fuel)

#print axioms exact_OpenActualFiveRoots

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeActualFiveRootsProofV1
