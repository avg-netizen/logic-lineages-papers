module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedMatrixCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! An accepted frame instance reads the source matrix and its actual selected result.
Frozen target SHA-256 `77885fe87ee19d975b077d466b2d99b31e49da92560bba99a75cebf997c0bae7`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedMatrixCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (zRelabel sucRelabel)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1 (exact_AdmittedFrameInstance)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
  (exact_FrameInstancePositive exact_FrameInstanceReports)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementProofV1 (exact_MatrixCursorAgreement)
open Paper16AccessibilityMilestoneStructuralStackAdmittedMatrixCasesTargetsV1

attribute [local irreducible] programGraph

private theorem frameRename {α β : Type} (j : α → β) (src dst bare : OTerm α) :
    (frameTerm src dst bare).relabel j = frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j) := by
  simp only [frameTerm,rawConsRename,zRelabel]

theorem exact_AdmittedMatrixInstanceCases : AdmittedMatrixInstanceCases := by
  intro scalar least H B α Γ src dst bare ty q r raw selected goal srcAddr dstAddr accepted use
  let seed := stackMatrixFrameSeed H
  let C := cursorSeed seed
  obtain ⟨checked,live⟩ := (exact_AdmittedFrameInstance scalar least seed B α Γ src dst bare q r).mp accepted
  have core := ((exact_FrameInstancePositive scalar (frameInstanceCore least C)
    B α Γ src dst bare q r).mp live).1
  apply programCases C ![bare,raw] goal
  intro β j Δ image keep ran
  have before := renameInto srcAddr j Δ keep
  have after := renameInto dstAddr j Δ keep
  have tested := renameInto core j Δ keep
  have valid := renameInto checked j Δ keep
  simp only [addressReportRename] at before after
  simp only [binaryInputsRename] at ran
  simp only [programRename,tripleInputsRename,frameRename,sucRelabel,zRelabel] at tested
  simp only [programRename,oneRename,frameRename,sucRelabel,zRelabel] at valid
  let s := src.relabel j
  let d := dst.relabel j
  let e := bare.relabel j
  let t := ty.relabel j
  let n := raw.relabel j
  let v := selected.relabel j
  have readL := ((exact_FrameInstanceReports least C B β Δ s d e (q.relabel j) (r.relabel j)
    s d t t n v image before after ran).mp tested).2.2.2
  have matrix := (exact_MatrixCursorAgreement H B β Δ e n image).mp ran
  exact use β j Δ image keep valid matrix readL

#print axioms exact_AdmittedMatrixInstanceCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedMatrixCasesProofV1
