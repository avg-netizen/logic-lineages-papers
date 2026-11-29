module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtCalibrationTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawCalibrationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRestrictedRawProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticConcreteCheckersChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralHopCarrierNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseCoverScratchNumericProjectionProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathAdvanceNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveFoldNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveNumericChecks

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtCalibrationProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticAllContextBits (addressRSBit)
open NumberedWindowInternalSparseApplicationFrontendTargets (ActualScalarCalibration)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualRawCalibration)
open NumberedWindowInternalDirectCoreNumericTargets (PositiveFit)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralHopCarrierNumericProof (exact_RawWithTargetCalibration)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralCountNumeric (exactLiteralCountFit)
open NumberedWindowInternalSparsePathAdvanceNumericChecks (exact_AdvanceComposition)
open NumberedWindowInternalSparsePositiveFoldNumericChecks (exact_FoldComposition)
open NumberedWindowInternalSparseAddressPositiveNumericChecks (exact_AddressPositiveComposition)
open NumberedWindowInternalSparseCoverScratchNumericProjectionProof (scratchVerticesValue)
open NumberedWindowArithmeticConcreteCheckersChecks (exact_AllFourOriginalCheckers)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1 (guardedHeadRules)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyProofV1 (exact_GuardedHeadRulesCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsFourRootsTargetsV1 (fourHeadRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawCalibrationProofV1 (exact_SelectRawCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRestrictedRawProofV1 (exact_StatRestrictedRawCalibration)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneConstructorStepExtCalibrationTargetsV2

theorem exact_ConstructorExtensionCalibration : ConstructorExtensionCalibration := by
  intro S K C cv tv i W L H Q raw closed cvFit tvFit iFit wFit lFit cFit hFit rank base rawFit
  let s := fixed S K
  let four := fourHeadRaw cv tv i L (guardedChildLeast W L) K H Q raw
  have guardedFit := exact_GuardedHeadRulesCalibration S K cv tv i W L Q raw
    closed cvFit tvFit iFit wFit lFit rank base rawFit
  have fourFit : ActualRawCalibration S.entries s four :=
    exact_SelectRawCalibration S K cv tv i W L H Q
      (guardedHeadRules cv tv i L (guardedChildLeast W L) (K.map encodeTy) Q raw)
      closed cvFit tvFit iFit wFit lFit hFit rank base guardedFit
  have iActual : ActualScalarCalibration s i := iFit
  let R := rawWithTarget i cv tv four L
  have targetFit := exact_RawWithTargetCalibration S.entries s i cv tv four L iActual cvFit tvFit fourFit lFit
  have advance := exact_AdvanceComposition S.entries s R L targetFit lFit
  have positive := (exact_FoldComposition S.entries s R L advance).2
  have addressFit := exact_AddressPositiveComposition S.entries s cv tv R L cvFit tvFit positive
  have pathFit : PositiveFit (addressPositive cv tv R L) (addressRSBit S K) := by
    intro source cert target
    have value := addressFit source cert target
    simpa only [s,(exact_AllFourOriginalCheckers S K).2.2.1] using value
  have finished := exact_StatRestrictedRawCalibration S K cv tv i C W L permutation Q four
    closed cvFit tvFit iFit wFit lFit pathFit exactLiteralCountFit (scratchVerticesValue C cFit s) rank base fourFit
  simpa only [constructorExt,four] using finished

#print axioms exact_ConstructorExtensionCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtCalibrationProofV1
