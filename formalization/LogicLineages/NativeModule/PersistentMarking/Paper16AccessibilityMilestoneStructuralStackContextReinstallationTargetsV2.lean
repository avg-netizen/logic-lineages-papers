module

public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseTypedRawInstallationTargets
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1

/-! Reinstall the actual typed context guard in the same calibrated tuple. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextReinstallationTargetsV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ValidWindow)
open NumberedWindowInternalFreshProbeParsedTyped (Inputs)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualContextGuard)
open NumberedWindowInternalSparseTuple (InstalledTupleAt)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard)

def ReinstallContextGuard : Prop :=
  ∀ (entries : Entries) (s : Settings) (W : List ProbeTy), ValidWindow s W →
  ∀ (i j cv newContext tv : Program 1) (d p₀ : Program 3)
    (raw : Program 5) (least : Program 3) (v : Inputs),
    InstalledTupleAt entries s W i j cv tv d p₀ raw least v →
    ActualContextGuard newContext →
    InstalledTupleAt entries s W i j newContext tv d p₀ raw least v

def ReinstallTypedContextGuard : Prop :=
  ∀ (entries : Entries) (s : Settings) (W : List ProbeTy), ValidWindow s W →
  ∀ (i j cv tv : Program 1) (d p₀ : Program 3)
    (raw : Program 5) (least : Program 3) (v : Inputs),
    InstalledTupleAt entries s W i j cv tv d p₀ raw least v →
    InstalledTupleAt entries s W i j (typedContextGuard tv) tv d p₀ raw least v

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextReinstallationTargetsV2

