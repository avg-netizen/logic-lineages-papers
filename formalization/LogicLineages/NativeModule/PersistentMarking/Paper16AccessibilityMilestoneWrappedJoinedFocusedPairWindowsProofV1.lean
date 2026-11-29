module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFocusedPairWindowsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFocusedMatrixWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1

/-! Frozen target SHA-256 057f108b5172936f2181ba6e2ed85da9a085fcb40e910d92053058df2ac13322. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFocusedPairWindowsProofV1

open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersOpenProofV1 (exact_OpenFocusCheckedMembers)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1 (exact_OpenTypedFocusPair)
open Paper16AccessibilityMilestoneWrappedJoinedFocusedMatrixWindowProofV1
  (exact_OpenActualConstructorMemberWindow exact_OpenActualScopedMatrixMemberWindow)
open Paper16AccessibilityMilestoneWrappedJoinedFocusedPairWindowsTargetsV1

theorem exact_OpenActualFocusedPairWindows : OpenActualFocusedPairWindows := by
  intro S K F Decl DA R TV HV fallback s Pl V baseM Q M Ann decl headers B α Γ numbered extras
    input depth src dst parsed parentTy head written stamp fixedField position left right ls rs a b ma mb ty
    scopeReport destination sourceLeft sourceRight parseLeft parseRight actualFocus annotationLeft annotationRight maColumn mbColumn
  have checked := (exact_OpenTypedFocusPair Ann B α Γ ![position,left,right] a b ty ty
    annotationLeft annotationRight).mpr actualFocus
  obtain ⟨_,⟨members⟩⟩ := exact_OpenFocusCheckedMembers B α Γ position left right ls rs a b
    parseLeft parseRight checked.1
  have qa := exact_OpenActualConstructorMemberWindow S K F Decl DA R TV HV fallback decl headers
    B α Γ numbered extras src parentTy head written stamp fixedField left ls a ty
    sourceLeft parseLeft ⟨members.conjunctionLeft⟩ annotationLeft
  have qb := exact_OpenActualConstructorMemberWindow S K F Decl DA R TV HV fallback decl headers
    B α Γ numbered extras src parentTy head written stamp fixedField right rs b ty
    sourceRight parseRight ⟨members.conjunctionRight⟩ annotationRight
  exact ⟨qa,qb,
    exact_OpenActualScopedMatrixMemberWindow S K F Decl DA R TV HV fallback decl headers
      B α Γ input depth src dst parsed a ma ty scopeReport destination qa maColumn,
    exact_OpenActualScopedMatrixMemberWindow S K F Decl DA R TV HV fallback decl headers
      B α Γ input depth src dst parsed b mb ty scopeReport destination qb mbColumn⟩

#print axioms exact_OpenActualFocusedPairWindows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFocusedPairWindowsProofV1
