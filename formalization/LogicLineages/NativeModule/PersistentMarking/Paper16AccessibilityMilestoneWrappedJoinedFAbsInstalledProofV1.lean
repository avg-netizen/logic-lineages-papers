module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsInstalledTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArrowTypingInstallProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArrowTypingProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneFreshApplicationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsAbstractionProofV1

/-! Frozen target SHA-256 97b953fe1af930136ca6a8156ec36e2636d7106dc1f6ddd0b63ac9436372dc65. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsInstalledProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteScalar finiteCodes)
open NumberedWindowInternalSparseApplicationFrontend (applicationCore)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open Paper16AccessibilityMilestoneArrowTypingInstallProofV2 (exact_StackedLiteralProbeReports)
open Paper16AccessibilityMilestoneArrowTypingProofV2 (exact_StoredTypingFromReports)
open Paper16AccessibilityMilestoneArrowTypingTargetsV2 (ApplicationResultCarrier)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag constructorArgument)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneFreshApplicationProofV2 (exact_FreshApplicationFromLeast)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsAbstractionProofV1 (exact_OpenWrappedFAbsAbstractionRoot)
open Paper16AccessibilityMilestoneWrappedJoinedFAbsInstalledTargetsV2

set_option maxHeartbeats 850000 in
theorem exact_OpenFAbsAbstractionInstalled : OpenFAbsAbstractionInstalled := by
  intro S K F Decl DA R TV HV fallback leaves Qr s Pl Tg base V Va H Pex X baseM
    C Q Base E L cv i U L₀ G types leaf old
    closed decl headers ranks A c fixedProbes hTv hCv leastEq scalarEq hApp hGuard rawEq
    freshLeast freshCarrier output ground joined reducts seed extrasFuel P Co installation
  have chosenScalar : A.scalar = finiteScalar (addressScalar A.contextGuard A.typeGuard Q A.least)
      (finiteCodes (sourceWindow K)) := by
    rw [hCv,hTv,leastEq]
    exact scalarEq
  have app : A.application = applicationCore A.least := by
    rw [leastEq]
    exact hApp
  have resultCarrier : ApplicationResultCarrier A c := by
    intro α Γ fn arg out applies
    rw [hGuard] at applies
    exact (output α Γ fn arg out applies).1
  have probes := exact_StackedLiteralProbeReports S K A Q chosenScalar app c resultCarrier
  rw [fixedProbes] at probes
  have stored := exact_StoredTypingFromReports A c probes
    (exact_FreshApplicationFromLeast S K (sourceWindow K) A hGuard c freshCarrier freshLeast)
  have bases : Co.base = coordinateBag i G types false := by
    simpa only [scalarEq,leastEq] using installation.base
  have arguments : P.argument = constructorArgument A.scalar G types := by
    simpa only [leastEq] using installation.argument
  exact exact_OpenWrappedFAbsAbstractionRoot S K F Decl DA R TV HV fallback leaves Qr Co
    closed decl headers ranks rfl bases A c P (statPairFuel C s K) extrasFuel rawEq leastEq scalarEq
    installation.head arguments installation.below stored ground joined reducts

#print axioms exact_OpenFAbsAbstractionInstalled

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFAbsInstalledProofV1
