module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsAbstractionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsCaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsGeometryProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsInstancesProofV1

/-! Frozen target SHA-256 144ea6c49485584f7e8a9134a8e2af7b113e866822880f471cd0c8fff8f30c71. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsAbstractionProofV1

open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsAbstractionTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedFAbsCaseProofV1 (exact_FAbsCaseFromGeometry)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsCaseTargetsV1 (FAbsRootGeometryAt FAbsRootInstancesAt)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsGeometryProofV1 (exact_OpenActualFAbsRootGeometry)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsInstancesProofV1 (exact_OpenFAbsInstancesComputable)

theorem exact_OpenWrappedFAbsAbstractionRoot : OpenWrappedFAbsAbstractionRoot := by
  intro S K F Decl DA R TV HV fallback leaves Qr Qc s Pl Tg base V Va H Pex X baseM
    C Q Base E L cv i U L₀ G types leaf old
    closed decl headers ranks rankEq baseEq A c P bf ef rawEq leastEq scalarEq headEq argEq belowEq stored ground joined reducts
  have geometry : FAbsRootGeometryAt A c Va := by
    intro τ α Γ ctx ty q w r src dst goal B edge root use
    exact exact_OpenActualFAbsRootGeometry S K F Decl DA R TV HV fallback leaves Qr decl headers
      A rawEq leastEq B α Γ ctx ty q w r dst goal edge.raw root edge.after use
  have known : FAbsRootInstancesAt A L₀ U c P Qc Va :=
    exact_OpenFAbsInstancesComputable S K F Decl DA R TV HV fallback Qc
      closed decl headers ranks rankEq baseEq A c P bf ef leastEq scalarEq headEq argEq belowEq stored
  exact exact_FAbsCaseFromGeometry S K (sourceWindow K) A L₀ U c P Qc Va ground joined reducts geometry known

#print axioms exact_OpenWrappedFAbsAbstractionRoot

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsAbstractionProofV1
