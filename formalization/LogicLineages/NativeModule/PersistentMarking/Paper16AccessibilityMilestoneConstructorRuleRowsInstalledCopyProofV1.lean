module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyCalibrationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelCalibrationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion.SourcePresentation
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyCalibrationProofV1 (exact_OriginalNumericCopyCheck)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductProofV1 (exact_CopyReductFromCanonicalGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1 (canonicalCopy)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelCalibrationProofV1 (exact_OriginalNumericLabelChecks)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1 (exact_RawRootAtFromReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1
  (exact_ScopedLabelRawOpen exact_ScopedLabelRawCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleProofV1
  (exact_ScopedRuleRawOpen exact_ScopedRuleRawCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1 (scopedRuleRaw)

theorem exact_GuardedHeadRulesCalibration : GuardedHeadRulesCalibration := by
  intro S K cv tv i W L Q raw closed cvFit tvFit scalarFit windowFit leastFit rank base rawFit
  let G := guardedChildLeast W L
  let types := K.map encodeTy
  let test := canonicalCopy i G types Q
  let copied := scopedRuleRaw cv tv L test 3 0 raw
  have fit := exact_ScopedRuleRawCalibration S.entries (fixed S K) cv tv L test 3 0 raw rawFit
    (exact_OriginalNumericCopyCheck S K cv tv i W L Q closed cvFit tvFit scalarFit windowFit leastFit rank base)
  exact exact_ScopedLabelRawCalibration S.entries (fixed S K) cv tv i L G types Q copied fit
    (exact_OriginalNumericLabelChecks S K cv tv i W L Q closed cvFit tvFit scalarFit windowFit leastFit rank base)

theorem exact_InstalledCopyReduct : InstalledCopyReduct := by
  intro S K W A c P Q G oldRaw bf ef τ listed headEq argumentEq belowEq rawEq
    α Γ ctx ty q w r src dst payload x y context type raw before after root frame copyShape
    targetCarrier targetType sourceArgs smaller
  let B := sourceBody A.presentation c
  let types := K.map encodeTy
  let test := canonicalCopy A.scalar G types Q
  let copied := scopedRuleRaw A.contextGuard A.typeGuard A.least test 3 0 oldRaw
  rw [rawEq] at raw
  have actual := (exact_ScopedLabelRawOpen A.contextGuard A.typeGuard A.scalar A.least G types Q
    copied B α Γ ctx ty q w r raw).1
  have selected := exact_RawRootAtFromReports 3 0 B α Γ ctx ty q w r payload root frame copyShape
  have gate := (exact_ScopedRuleRawOpen A.contextGuard A.typeGuard A.least test 3 0 oldRaw
    B α Γ ctx ty q w r src dst actual).2 context type before after selected
  exact exact_CopyReductFromCanonicalGate S K W A c P Q G bf ef τ listed headEq argumentEq belowEq
    α Γ y x targetCarrier targetType sourceArgs smaller gate

#print axioms exact_GuardedHeadRulesCalibration
#print axioms exact_InstalledCopyReduct

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyProofV1
