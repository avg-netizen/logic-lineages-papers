module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCoverScratchTargets

/-! Numerical calibration of Fable G's actual composite constructor extension.
All inputs are the original program calibrations. The positive-path calibration
used by Stat is derived, not assumed. This supplies installation only; it is
neither an open object-term law nor a constructorStep field. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtCalibrationTargetsV2

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowScalarAlgorithm (scalar)
open NumberedWindowTypedProbe (typed)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualContextGuard ActualTypeGuard)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualRawCalibration ActualLeastCalibration)
open NumberedWindowInternalSparseCoverScratchTargets (ActualSelectedCoverOutput)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)

def ConstructorExtensionCalibration : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (C : Program 3) (cv tv i : Program 1)
    (W L : Program 3) (H : Program 2) (Q : ConstructorPrograms) (raw : Program 5),
    DecisionSourceUniverse.Closed K → ActualContextGuard cv → ActualTypeGuard tv →
    ScalarFit i (scalar (fixed S K)) → ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L → ActualSelectedCoverOutput C →
    (∀ ty p, evaluate H (ty ::ᵥ p ::ᵥ nil) = (typed (fixed S K) ty p).toNat) →
    Q.rank = headRank S K →
    Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false →
    ActualRawCalibration S.entries (fixed S K) raw →
    ActualRawCalibration S.entries (fixed S K) (constructorExt S K C cv tv i W L H Q raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtCalibrationTargetsV2
