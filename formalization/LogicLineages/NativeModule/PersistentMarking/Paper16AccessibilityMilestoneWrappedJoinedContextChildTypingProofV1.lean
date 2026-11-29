module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedFocusedMatrixWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowOriginalProbeTotalChecks

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowOriginalProbeTotalChecks (exact_FormulaTypeCoding)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1 (exact_OpenLexicalFiniteMember)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1 (exact_OpenTypedFocusPair)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersOpenProofV1 (exact_OpenFocusCheckedMembers)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedFocusedMatrixWindowProofV1 (exact_OpenActualConstructorMemberWindow)
open Paper16AccessibilityMilestoneWrappedJoinedSelectTypeProofV1 (exact_OpenCommonSelectChosenType)

attribute [local irreducible] programGraph

theorem exact_OpenContextFocusedChildWindows : OpenContextFocusedChildWindows := by
  intro S K F Decl DA R TV HV fallback s Pl V baseM Q decl headers B α Γ numbered extras
    ctx parentTy head written stamp fixedField index left right ls rs a b ty
    leftWindow rightWindow parseLeft parseRight realFocus annA annB
  have focus := (exact_OpenTypedFocusPair (annType F Decl) B α Γ ![index,left,right] a b ty ty annA annB).mpr
    realFocus
  obtain ⟨physical,⟨members⟩⟩ := exact_OpenFocusCheckedMembers B α Γ index left right ls rs a b
    parseLeft parseRight focus.1
  have first := exact_OpenActualConstructorMemberWindow S K F Decl DA R TV HV fallback decl headers
    B α Γ numbered extras ctx parentTy head written stamp fixedField left ls a ty
    leftWindow parseLeft ⟨members.conjunctionLeft⟩ annA
  have last := exact_OpenActualConstructorMemberWindow S K F Decl DA R TV HV fallback decl headers
    B α Γ numbered extras ctx parentTy head written stamp fixedField right rs b ty
    rightWindow parseRight ⟨members.conjunctionRight⟩ annB
  exact ⟨physical,first,last⟩

private theorem matchingCodes (K : List Ty) : finiteCodes (sourceWindow K) = K.map encodeTy := by
  simp only [finiteCodes,sourceWindow,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro t _
  exact exact_FormulaTypeCoding t

theorem exact_OpenContextChildTypeCodes : OpenContextChildTypeCodes := by
  intro S K F Decl DA R TV HV fallback s Pl V Tg baseM Q headers guards B α Γ ctx ty child report
  have grammar := (exact_OpenCommonSelectChosenType S K F Decl DA R TV HV fallback headers B α Γ ctx ty child report).2
  have listed := (exact_OpenLexicalFiniteMember (K.map encodeTy) B α Γ ty).mp grammar
  have rankType : D B Γ (literalMembership (finiteCodes (sourceWindow K)) ty) := by
    rw [matchingCodes K]
    exact listed
  exact ⟨listed,rankType,(guards B α Γ ty rankType).2⟩

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingProofV1.exact_OpenContextFocusedChildWindows
#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextChildTypingProofV1.exact_OpenContextChildTypeCodes
