module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledLabelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledLabelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.SourcePresentation
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelProofV2 (exact_CanonicalLabelsFromRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsInstalledLabelTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelReductProofV1 (exact_LabelReductFromCanonicalGate)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelUseProofV1 (exact_RawRootAtFromReports)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelProofV1 (exact_ScopedLabelRawOpen)

theorem exact_InstalledMarkLowerReduct : InstalledMarkLowerReduct := by
  intro S K W A c P Q slot oldRaw bf ef τ listed headEq argumentEq belowEq rawEq
    α Γ ctx ty q w r src dst payload x y context type raw srcRun dstRun root frame tag
    targetCarrier targetType sourceArgs smaller
  let B := sourceBody A.presentation c
  let types := K.map encodeTy
  rw [rawEq] at raw
  have guarded := (exact_ScopedLabelRawOpen A.contextGuard A.typeGuard A.scalar A.least slot types Q
    oldRaw B α Γ ctx ty q w r raw).2 context type
  have gate := exact_CanonicalLabelsFromRaw A.scalar A.least slot types Q oldRaw
    B α Γ ctx ty q w r src dst guarded srcRun dstRun
  apply exact_LabelReductFromCanonicalGate S K W A c P Q slot bf ef τ listed headEq argumentEq belowEq
    α Γ y x targetCarrier targetType sourceArgs smaller
  rcases tag with mark | lower
  · exact Or.inl (gate.2.1 (exact_RawRootAtFromReports 0 1 B α Γ ctx ty q w r payload root frame mark))
  · exact Or.inr (gate.2.2 (exact_RawRootAtFromReports 1 0 B α Γ ctx ty q w r payload root frame lower))

#print axioms exact_InstalledMarkLowerReduct

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledLabelProofV1
