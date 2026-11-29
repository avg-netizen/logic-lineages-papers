module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildBoundSyntaxFrontSelectionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneInstalledPacketV2
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets

/-! Frozen 28 November 2026 (Fable F, local Fable continuation): the installation layer of the
common final tuple, second form. `CommonTupleInstallTargetsV1` is kept unchanged; this form
differs only in the order of quantifiers and one exported equation, at the request of the
constructor lane (`fableG/TUPLE-REQUESTS.md`, "One thing I need from layer 0").

The probe inputs of the installed window are chosen from the window and least programs alone,
BEFORE the raw program: a constructor-guard extension of the raw program may therefore contain
the probe type checker `chosenH placed W` of the same window without circularity. For every
calibrated raw program the installed window then has `A.probes = placed` literally.

Not claimed: any `OpenRows` field, any joined rule, any property of `W`, `L` or `raw` beyond
their numerical calibration, or that any particular program is calibrated. A numerical
calibration is used here only where the original installation theorems use it, namely to rebuild
the source body; it is never used as an open-term law. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstallTargetsV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy ValidWindow)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (Inputs)
open NumberedWindowInternalLiteralCoveredMemo (WindowSeedsCovered)
open NumberedWindowRawExchangeSymmetryTargets (HeadPairsSymmetric)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualTypeGuard)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration ActualRawCalibration)
open NumberedWindowInternalSparseCanonicalAddressThinDefinitions (addressScalar)
open NumberedWindowInternalSparseApplicationFrontend (applicationCore applicationGuard)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes finiteScalar)
open NumberedWindowInternalLiteralDirectCarrierInstalledProof (Packet)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)

/-- Settings-generic form: the probe inputs depend on the window and least programs only. -/
def TypedContextPacket : Prop :=
  ∀ (xs : Entries) (s : Settings) (P : List ProbeTy)
    (_valid : ValidWindow s P) (_seeds : WindowSeedsCovered s)
    (_symmetric : HeadPairsSymmetric s.equivalentHeads),
    ∃ (tv : Program 1) (oldLeaf : Nat → Program 3),
      ActualTypeGuard tv ∧
      LeafFit (NumberedWindowRootDispatchAlgorithm.fixed xs s.window.2) (leafAtAuxiliary oldLeaf) ∧
      ∀ (W L : Program 3),
        ActualPackedWindow s W → ActualLeastCalibration s L →
        ∃ placed : Inputs,
          placed.applicationGuard =
            applicationGuard
              (finiteScalar (addressScalar (typedContextGuard tv) tv W L) (finiteCodes P)) L ∧
          ∀ raw : Program 5, ActualRawCalibration xs s raw →
            Packet xs s P
              (finiteScalar (addressScalar (typedContextGuard tv) tv W L) (finiteCodes P))
              (typedContextGuard tv) tv raw L (applicationCore L) placed

/-- The same at the fixed settings of a closed source universe, as an installed window whose
probe inputs are fixed before the raw program. -/
def TypedContextInstallation : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
    ∃ (tv : Program 1) (oldLeaf : Nat → Program 3),
      ActualTypeGuard tv ∧
      LeafFit
        (NumberedWindowRootDispatchAlgorithm.fixed S.entries
          (NumberedWindowArithmeticScalarTargets.fixed S K).window.2)
        (leafAtAuxiliary oldLeaf) ∧
      ∀ (W L : Program 3),
        ActualPackedWindow (NumberedWindowArithmeticScalarTargets.fixed S K) W →
        ActualLeastCalibration (NumberedWindowArithmeticScalarTargets.fixed S K) L →
        ∃ placed : Inputs,
          placed.applicationGuard =
            applicationGuard
              (finiteScalar (addressScalar (typedContextGuard tv) tv W L)
                (finiteCodes (sourceWindow K))) L ∧
          ∀ raw : Program 5,
            ActualRawCalibration S.entries (NumberedWindowArithmeticScalarTargets.fixed S K) raw →
            ∃ A : InstalledWindow S K (sourceWindow K),
              A.probes = placed ∧
              A.typeGuard = tv ∧
              A.contextGuard = typedContextGuard tv ∧
              A.raw = raw ∧
              A.least = L ∧
              A.scalar =
                finiteScalar (addressScalar (typedContextGuard tv) tv W L)
                  (finiteCodes (sourceWindow K)) ∧
              A.application = applicationCore L ∧
              A.probes.applicationGuard = applicationGuard A.scalar A.least

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstallTargetsV2
