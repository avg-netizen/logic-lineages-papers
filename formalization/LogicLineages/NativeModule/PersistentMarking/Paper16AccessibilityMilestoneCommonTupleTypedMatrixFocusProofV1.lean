module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleFocusCheckedIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixFocusNaturalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen3b677038b9c5ab712caaef199b1d153f8a85b45cb6f93c7669ac3cbd65135fd1.
Original positive parser outputs identify both actual matrix scratch maps. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePair (pairTerm)
open Paper16AccessibilityMilestoneCommonTupleMatrixFocusNaturalProofV1 (exact_OpenMatrixFocusNatural)
open Paper16AccessibilityMilestoneCommonTupleFocusCheckedIntroProofV1 (exact_OpenFocusCheckedIntro)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusProofV1 (exact_OpenTypedFocusErase exact_OpenTypedFocusPair)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersOpenProofV1 (exact_OpenFocusCheckedMembers)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2 (exact_MatrixScratchParser)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry matrixScratchInputs)
open Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryProofV1 (exact_MatrixScratchEntryExactly)
open Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberProofV1 (exact_OpenScratchMapMemberImage)
open Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusTargetsV1
attribute [local irreducible] programGraph

theorem exact_OpenTypedMatrixFocusNatural : OpenTypedMatrixFocusNatural := by
  intro bound Ann B α Γ input depth position left right ls rs a b mappedLeft mappedRight ms mt ma mb ty
    parsedL parsedR mappedParseL mappedParseR original leftRun rightRun aRun bRun annotationA annotationB
  have checked := exact_OpenTypedFocusErase Ann B α Γ ![position,left,right] (pairTerm a b) original
  obtain ⟨plain,members⟩ := exact_OpenFocusCheckedMembers B α Γ position left right ls rs a b parsedL parsedR checked
  have natural := exact_OpenMatrixFocusNatural bound B α Γ input depth position left right a b
    mappedLeft mappedRight ma mb plain leftRun rightRun aRun bRun
  have inputsL : D B Γ (matrixScratchInputs bound left input depth ls mappedLeft) :=
    ⟨Derivation.conjunctionIntroduction (Classical.choice parsedL) (Classical.choice leftRun)⟩
  have inputsR : D B Γ (matrixScratchInputs bound right input depth rs mappedRight) :=
    ⟨Derivation.conjunctionIntroduction (Classical.choice parsedR) (Classical.choice rightRun)⟩
  have mapL := (exact_MatrixScratchParser bound B α Γ left input depth ls mappedLeft ms inputsL).mpr mappedParseL
  have mapR := (exact_MatrixScratchParser bound B α Γ right input depth rs mappedRight mt inputsR).mpr mappedParseR
  have entryA := (exact_MatrixScratchEntryExactly bound B α Γ input depth a ma).mpr aRun
  have entryB := (exact_MatrixScratchEntryExactly bound B α Γ input depth b mb).mpr bRun
  obtain ⟨members⟩ := members
  have occurrenceA := exact_OpenScratchMapMemberImage (matrixScratchEntry bound) B α Γ input depth ls ms a ma
    ⟨Derivation.conjunctionLeft members⟩ mapL entryA
  have occurrenceB := exact_OpenScratchMapMemberImage (matrixScratchEntry bound) B α Γ input depth rs mt b mb
    ⟨Derivation.conjunctionRight members⟩ mapR entryB
  have mappedChecked := exact_OpenFocusCheckedIntro B α Γ position mappedLeft mappedRight ms mt ma mb
    mappedParseL mappedParseR occurrenceA occurrenceB natural
  exact (exact_OpenTypedFocusPair Ann B α Γ ![position,mappedLeft,mappedRight] ma mb ty ty annotationA annotationB).mp
    ⟨mappedChecked,⟨refl ty⟩⟩
#print axioms exact_OpenTypedMatrixFocusNatural
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedMatrixFocusProofV1
