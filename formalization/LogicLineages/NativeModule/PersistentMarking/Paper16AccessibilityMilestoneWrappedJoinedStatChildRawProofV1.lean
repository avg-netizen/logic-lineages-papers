module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedParentHopsProof

/-! Frozen target SHA-256 8564e12e6a0246c39bceb1df3546be4aa3f7cf4822e28c3bc2afd7312633421c. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildRawProofV1

open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathProofV1 (exact_UpgradedNonStatRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (nonStatRaw)
open NumberedWindowInternalLiteralJoinedParentHopsProof (exact_OpenRawWithTargetUnderlying)
open Paper16AccessibilityMilestoneWrappedJoinedStatChildRawTargetsV1

theorem exact_OpenStatChildRaw : OpenStatChildRaw := by
  intro i cv tv test middle L B α Γ ctx ty q w r held
  exact exact_UpgradedNonStatRaw cv tv middle test B α Γ ![ctx,ty,q,w,r]
    (exact_OpenRawWithTargetUnderlying i cv tv (nonStatRaw middle) L ctx ty q w r held)

#print axioms exact_OpenStatChildRaw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatChildRawProofV1
