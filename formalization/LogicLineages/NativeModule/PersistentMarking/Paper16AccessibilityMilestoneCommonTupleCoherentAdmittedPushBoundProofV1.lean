module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentAdmittedPushBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentPushBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushProofV1

/-! The actual admitted stack inherits the full coherent pushed-bound law
through the existing checked instance-erasure and restoration adapter. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentAdmittedPushBoundProofV1

open Paper16AccessibilityMilestoneCommonTupleCoherentPushBoundProofV1 (exact_CoherentValidatedPushBound)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushProofV1 (exact_AdmittedPushBoundTransfer)
open Paper16AccessibilityMilestoneCommonTupleCoherentAdmittedPushBoundTargetsV1

theorem exact_CoherentAdmittedPushBound : CoherentAdmittedPushBound := by
  intro S K W A s X inner seed F Decl DA R HV V₀ M head argument tv T Pl Tg V baseM former base
    C Q Base E P scalarEq leastEq codes guards selected keeps c typing
  exact exact_AdmittedPushBoundTransfer S K W A c seed head argument
    (exact_CoherentValidatedPushBound S K W A s X inner seed F Decl DA R HV V₀ M head argument
      scalarEq leastEq codes guards selected keeps c typing)

#print axioms exact_CoherentAdmittedPushBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleCoherentAdmittedPushBoundProofV1
