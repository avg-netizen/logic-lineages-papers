module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildNumericTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRestrictedRawTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering
open List.Vector
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticAllContextBits (addressRSBit)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalDirectCoreNumericTargets (PositiveFit CountFit)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualContextGuard ActualTypeGuard)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration ActualRawCalibration)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowScalarAlgorithm (scalar vertices)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat statRaw)

def StatRestrictedRawCalibration : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (cv tv i : Program 1) (C W L : Program 3)
    (count : Program 2) (Q : ConstructorPrograms) (raw : Program 5),
    let s := fixed S K
    let oldPath := addressPositive cv tv (rawWithTarget i cv tv raw L) L
    let checked := compiledStat S K C i W L (statChildPath i cv tv raw L) count Q
    DecisionSourceUniverse.Closed K → ActualContextGuard cv → ActualTypeGuard tv →
    ScalarFit i (scalar s) → ActualPackedWindow s W → ActualLeastCalibration s L →
    PositiveFit oldPath (addressRSBit S K) → CountFit count →
    (∀ n, evaluate (scratchVertices C s) (n ::ᵥ nil) = numbersNumber (vertices s n)) →
    Q.rank = headRank S K → Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false →
    ActualRawCalibration S.entries s raw →
    ActualRawCalibration S.entries s (statRaw cv tv checked raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRestrictedRawTargetsV1
