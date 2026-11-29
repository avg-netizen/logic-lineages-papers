module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedBodyReattachProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildRawProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralLambdaChildRawRebuildProof (exact_OpenRebuildLambdaChildRaw)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachProofV1 (exact_RawReattachFromFiveRootsAt)
open Paper16AccessibilityMilestoneWrappedJoinedBodyReattachTargetsV2 (FiveLocalRootReattachmentsAt)
open Paper16AccessibilityMilestoneWrappedJoinedContextChildRawTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenContextChildWrappedRaw : OpenContextChildWrappedRaw := by
  intro S K F Decl DA R TV HV fallback leaf Qr s Pl Tg base V Va baseM Q C Ann other old P
    A rawEq B α Γ ctx ty q w r localRoots first last accepted
  let H := chosenH A.probes (sourceWindow K)
  let W := constructorExt S K C A.contextGuard A.typeGuard A.scalar Q A.least H Qr old
  have roots : FiveLocalRootReattachmentsAt B old W leaf := by
    simpa only [W,H,rawEq] using localRoots
  have rebuilt := exact_OpenRebuildLambdaChildRaw s base Tg V TV baseM leaf other ctx ty q w r
    first last accepted
  rw [rawEq]
  exact exact_RawReattachFromFiveRootsAt S K C s leaf (lambdaFallback other) base base Tg Va Tg
    A.contextGuard A.typeGuard A.scalar Q A.least H Qr B roots α Γ ctx ty q w r rebuilt

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildRawProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildRawProofV1.exact_OpenContextChildWrappedRaw
