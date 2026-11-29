module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusTargetsV2
open Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusProofV1 (exact_OpenTypedMatrixFocusNatural)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1 (exact_OpenCommonSelectChosenType)
attribute [local irreducible] programGraph

theorem exact_OpenActualTypedMatrixFocus : OpenActualTypedMatrixFocus := by
  intro S K F Decl DA R TV HV fallback bound s Pl V baseM Q headers B α Γ
    input depth position left right ls rs a b mappedLeft mappedRight ms mt ma mb ctx ty
    leftParsed rightParsed mappedLeftParsed mappedRightParsed focused mappedL mappedR mappedA mappedB
    leftWindow rightWindow
  have annLeft := (exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback headers
    B α Γ ctx ty ma leftWindow).1
  have annRight := (exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback headers
    B α Γ ctx ty mb rightWindow).1
  exact exact_OpenTypedMatrixFocusNatural bound (annType F Decl) B α Γ
    input depth position left right ls rs a b mappedLeft mappedRight ms mt ma mb ty
    leftParsed rightParsed mappedLeftParsed mappedRightParsed focused mappedL mappedR mappedA mappedB
    annLeft annRight
#print axioms exact_OpenActualTypedMatrixFocus
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleActualTypedMatrixFocusProofV1
