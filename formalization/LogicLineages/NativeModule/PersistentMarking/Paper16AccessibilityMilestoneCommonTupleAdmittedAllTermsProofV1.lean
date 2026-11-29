module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAdmittedAllTermsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAdmittedOpenRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedClosedAllTermsProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAdmittedAllTermsProofV1
open Paper16AccessibilityMilestoneCommonTupleAdmittedAllTermsTargetsV1
open Paper16AccessibilityMilestoneCommonTupleAdmittedOpenRowsProofV1 (exact_AdmittedOpenRows)
open Paper16AccessibilityMilestoneOpenRowsProofV3 (exact_AllTermsFromOpenRows)
open Paper16AccessibilityMilestoneWrappedJoinedClosedAllTermsProofV1 (exact_ClosedAllTermsFromJoined)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRankBound)

theorem exact_AdmittedAllTerms : AdmittedAllTerms := by
  intro S K W A L0 U c Q bt seed bf ef P Co closed guard joined typing bound lam general shape beta push remaining
  have rows := exact_AdmittedOpenRows S K W A L0 U c Q bt seed bf ef guard joined typing
    bound lam shape beta push remaining
  exact exact_AllTermsFromOpenRows S K W A L0 U c closed guard joined general
    (exact_ClosedAllTermsFromJoined S K W A L0 U c joined typing) P Co (headRankBound S K) bt rows

#print axioms exact_AdmittedAllTerms
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAdmittedAllTermsProofV1
