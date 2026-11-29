module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildBoundSyntaxFrontSelectionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneInstalledPacketV2
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets

/-! Frozen 28 November 2026 (Fable F, local Fable continuation): the installation layer of the
common final tuple for the seven residual `OpenRows` fields.

One original type guard `tv` and one original calibrated leaf family are chosen from the original
installed tuple. For EVERY calibrated window program `W`, least program `L` and raw program `raw`
there is then an installed window whose context guard is literally `typedContextGuard tv`, whose
scalar is the finite address scalar over that context guard, `tv`, `W` and `L`, and whose raw,
least and application programs are literally the supplied ones. The raw program is not wrapped
again: a caller supplies the final raw program, including the atomic guard and any constructor
root guards, together with its all-input calibration.

Not claimed: any `OpenRows` field, any joined rule, any property of `W`, `L` or `raw` beyond
their numerical calibration, or that any particular program is calibrated. A numerical
calibration is used here only where the original installation theorems use it, namely to rebuild
the source body; it is never used as an open-term law. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstallTargetsV1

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

/-- Settings-generic form: the original tuple reinstalled with the typed context guard, an
arbitrary calibrated raw and least program, and the finite address scalar over an arbitrary
calibrated window program. -/
def TypedContextPacket : Prop :=
  ∀ (xs : Entries) (s : Settings) (P : List ProbeTy)
    (_valid : ValidWindow s P) (_seeds : WindowSeedsCovered s)
    (_symmetric : HeadPairsSymmetric s.equivalentHeads),
    ∃ (tv : Program 1) (oldLeaf : Nat → Program 3),
      ActualTypeGuard tv ∧
      LeafFit (NumberedWindowRootDispatchAlgorithm.fixed xs s.window.2) (leafAtAuxiliary oldLeaf) ∧
      ∀ (W L : Program 3) (raw : Program 5),
        ActualPackedWindow s W → ActualLeastCalibration s L → ActualRawCalibration xs s raw →
        ∃ placed : Inputs,
          Packet xs s P
            (finiteScalar (addressScalar (typedContextGuard tv) tv W L) (finiteCodes P))
            (typedContextGuard tv) tv raw L (applicationCore L) placed ∧
          placed.applicationGuard =
            applicationGuard
              (finiteScalar (addressScalar (typedContextGuard tv) tv W L) (finiteCodes P)) L

/-- The same at the fixed settings of a closed source universe, as an installed window. -/
def TypedContextInstallation : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
    ∃ (tv : Program 1) (oldLeaf : Nat → Program 3),
      ActualTypeGuard tv ∧
      LeafFit
        (NumberedWindowRootDispatchAlgorithm.fixed S.entries
          (NumberedWindowArithmeticScalarTargets.fixed S K).window.2)
        (leafAtAuxiliary oldLeaf) ∧
      ∀ (W L : Program 3) (raw : Program 5),
        ActualPackedWindow (NumberedWindowArithmeticScalarTargets.fixed S K) W →
        ActualLeastCalibration (NumberedWindowArithmeticScalarTargets.fixed S K) L →
        ActualRawCalibration S.entries (NumberedWindowArithmeticScalarTargets.fixed S K) raw →
        ∃ A : InstalledWindow S K (sourceWindow K),
          A.typeGuard = tv ∧
          A.contextGuard = typedContextGuard tv ∧
          A.raw = raw ∧
          A.least = L ∧
          A.scalar =
            finiteScalar (addressScalar (typedContextGuard tv) tv W L)
              (finiteCodes (sourceWindow K)) ∧
          A.application = applicationCore L ∧
          A.probes.applicationGuard = applicationGuard A.scalar A.least

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstallTargetsV1
