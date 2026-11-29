module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantTargetsV1

/-! Source-exact numeric calibration for the two canonical label checks. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelCalibrationTargetsV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualContextGuard ActualTypeGuard)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowScalarAlgorithm (scalar)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (NumericLabelChecks)

def OriginalNumericLabelChecks : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (cv tv i : Program 1) (slotGuard L : Program 3)
    (Q : ConstructorPrograms),
    DecisionSourceUniverse.Closed K →
    ActualContextGuard cv → ActualTypeGuard tv →
    ScalarFit i (scalar (fixed S K)) →
    ActualPackedWindow (fixed S K) slotGuard →
    ActualLeastCalibration (fixed S K) L →
    Q.rank = headRank S K →
    Q.base = coordinateBag i (guardedChildLeast slotGuard L) (K.map encodeTy) false →
    NumericLabelChecks S.entries (fixed S K) cv tv i L (guardedChildLeast slotGuard L) (K.map encodeTy) Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelCalibrationTargetsV1
