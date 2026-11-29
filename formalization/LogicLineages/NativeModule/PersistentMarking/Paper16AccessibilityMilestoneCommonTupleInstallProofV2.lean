module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstallTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextReinstallationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildBoundSyntaxFrontSelectionProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDirectCarrierInstalledProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowInternalFreshProbeDispatchOriginalWindowChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalFixedSeedCoverageProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalFixedSettingsProof

/-! Fable F, 28 November 2026. Proof of the frozen installation layer, second form
(`Paper16AccessibilityMilestoneCommonTupleInstallTargetsV2`, probe inputs fixed before the raw program): the original paired covered tuple is
reinstalled, in this order, with the typed context guard, the supplied raw program, the supplied
least program, the guarded application and the finite address scalar; the direct-carrier packet
is then rebuilt on the supplied raw program itself. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstallProofV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowChecks (exact_OriginalValidWindow)
open NumberedWindowOriginalFixedSeedCoverageProof (exact_FixedWindowSeedsCovered)
open NumberedWindowOriginalFixedSettingsProof (exact_FixedHeadPairsSymmetric)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalSparseCoverGuardedExchangeTargets (guardedExchange)
open NumberedWindowInternalMeasuredPairedGuardedThinNumericProof (pairedExchange)
open NumberedWindowInternalLiteralCoveredTypedAuxCasesProof (ActiveRaw)
open NumberedWindowInternalLiteralPairedAuxInstalledProof (exact_ConcretePairedCoveredTypedAuxTuple)
open NumberedWindowInternalSparsePackedLeast (packedLeastProgram)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalLiteralCanonicalScalarNumericProof (exact_LiteralAddressScalarCalibration)
open NumberedWindowInternalLiteralScalarReinstallThinProof (exact_ReinstallLiteralScalar)
open NumberedWindowInternalSparseLeastInstallationChecks (exact_ReinstallCalibratedLeast)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparseApplicationFrontend (applicationCore applicationGuard)
open NumberedWindowInternalSparseApplicationReinstall (frontendInputs)
open NumberedWindowInternalSparseApplicationReinstallChecks (exact_ReinstallGuardedApplicationTuple)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectTypedListTargets (jRaw)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralDirectCarrierInstalledProof (Packet exact_ReinstallLiteralDirectCarrier)
open NumberedWindowInternalLiteralFiniteScalarGuardProof
  (finiteCodes finiteScalar exact_LiteralFiniteScalarCalibration)
open NumberedWindowInternalSparseTypedRawInstallationChecks (exact_ReinstallCalibratedRawTuple)
open Paper16AccessibilityMilestoneInstalledPacketV2 (installedOfPacket)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)
open Paper16AccessibilityMilestoneStructuralStackTypedContextNumericProofV1
  (exact_TypedContextGuardCalibrated)
open Paper16AccessibilityMilestoneStructuralStackContextReinstallationProofV2
  (exact_ReinstallTypedContextGuard)
open Paper16AccessibilityMilestoneCommonTupleInstallTargetsV2

theorem exact_TypedContextPacket : TypedContextPacket := by
  intro xs s P valid seeds symmetric
  obtain ⟨oldI,cv,tv,oldLeaf,oldC,oldOther,oldDirected,oldRawBase,oldRawT,oldV,v,orig,_⟩ :=
    exact_ConcretePairedCoveredTypedAuxTuple xs s P valid seeds symmetric
  have calls := orig.physical.2.2.1
  refine ⟨tv,oldLeaf,calls.2.1,orig.fit,?_⟩
  intro W L windowFit hL
  let cv' := typedContextGuard tv
  let oldX := guardedExchange oldC s (pairedExchange oldDirected)
  let oldL := packedLeastProgram oldC oldX (coveredMemoWindow oldC s oldRawBase oldRawT oldV) s
  let oldRaw := ActiveRaw oldC s oldLeaf oldOther oldRawBase oldRawT oldV
  let r := addressPositive cv tv oldRaw oldL
  let d := dCore oldI r permutation
  let i := finiteScalar (addressScalar cv' tv W L) (finiteCodes P)
  let v₀ := frontendInputs oldI L v
  refine ⟨frontendInputs i L v₀,rfl,?_⟩
  intro raw rawFit
  have typed := exact_ReinstallTypedContextGuard xs s P valid oldI (jRaw oldI) cv tv d
    (applicationCore oldL) oldRaw oldL v orig.physical
  have repl := exact_ReinstallCalibratedRawTuple xs s P valid oldI (jRaw oldI) cv' tv d
    (applicationCore oldL) oldRaw raw oldL v typed rawFit
  have lifted := exact_ReinstallCalibratedLeast xs s P valid oldI (jRaw oldI) cv' tv d
    (applicationCore oldL) raw oldL L v repl hL
  have app := (exact_ReinstallGuardedApplicationTuple xs s P valid oldI (jRaw oldI)
    cv' tv d (applicationCore oldL) raw L v lifted).2
  have contextFit := exact_TypedContextGuardCalibrated tv calls.2.1
  have scalarFit := exact_LiteralAddressScalarCalibration s cv' tv W L contextFit calls.2.1
    windowFit hL
  have cal := exact_LiteralFiniteScalarCalibration s (addressScalar cv' tv W L) P valid.1 scalarFit
  have rebuilt := (exact_ReinstallLiteralScalar xs s P valid i oldI (jRaw oldI) cv' tv d
    (applicationCore L) raw L v₀ cal app).2
  exact exact_ReinstallLiteralDirectCarrier xs s P valid i (jRaw oldI) cv' tv d (applicationCore L)
    raw L (frontendInputs i L v₀) rebuilt

theorem exact_TypedContextInstallation : TypedContextInstallation := by
  intro S K closed
  have valid := exact_OriginalValidWindow S K closed
  obtain ⟨tv,oldLeaf,typeFit,leafFit,build⟩ :=
    exact_TypedContextPacket S.entries (fixed S K) (sourceWindow K) valid
      (exact_FixedWindowSeedsCovered S K) (exact_FixedHeadPairsSymmetric S K)
  refine ⟨tv,oldLeaf,typeFit,leafFit,?_⟩
  intro W L windowFit leastFit
  obtain ⟨placed,placedApp,packets⟩ := build W L windowFit leastFit
  refine ⟨placed,placedApp,?_⟩
  intro raw rawFit
  exact ⟨installedOfPacket valid
      (finiteScalar (addressScalar (typedContextGuard tv) tv W L) (finiteCodes (sourceWindow K)))
      (typedContextGuard tv) tv raw L (applicationCore L) placed (packets raw rawFit),
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,placedApp⟩

#print axioms exact_TypedContextPacket
#print axioms exact_TypedContextInstallation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstallProofV2
