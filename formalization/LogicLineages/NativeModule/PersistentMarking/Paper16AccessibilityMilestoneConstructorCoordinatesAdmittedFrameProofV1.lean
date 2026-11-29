module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAdmittedFrameTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAdmittedFrameProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalApplicationCertificateConstructors (graph3)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph3Rename)
open ID1Completion.InternalControlGraphSupportProof (programRename projectionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z zRelabel sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicRefinement (freeSource bottomSource)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (oneRename)
open Paper16AccessibilityMilestoneStructuralStackAdmittedProofV1 (exact_AdmittedFrameInstance)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
  (exact_FrameInstancePositive exact_FrameInstanceReports)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm frameInstanceCore)
open Paper16AccessibilityMilestoneStructuralStackMatrixCursorAgreementProofV1 (exact_MatrixCursorAgreement)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (stackGuard atInput retainAtom)
open Paper16AccessibilityMilestoneConstructorCoordinatesAdmittedFrameTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem frameRename {β : Type} (j : α → β) (src dst bare : OTerm α) :
    (frameTerm src dst bare).relabel j = frameTerm (src.relabel j) (dst.relabel j) (bare.relabel j) := by
  simp only [frameTerm,rawConsRename,zRelabel]

private theorem resultGuard (scalar : Program 1) (e q r : OTerm α)
    (computed : D B Γ (graph3 (stackGuard scalar) (suc z) e q r)) :
    D B Γ (unary scalar (suc z) r) := by
  let xs : Fin 3 → OTerm α := ![e,q,r]
  obtain ⟨both⟩ := conjunctionRecover (atInput scalar 2)
    (ID1Completion.InternalAcceptance.conjunction (retainAtom freeSource) (retainAtom bottomSource)) xs computed
  apply compositionRecover scalar (fun _ : Fin 1 => .projection 2) (suc z) xs ![r] ⟨Derivation.conjunctionLeft both⟩
  intro i
  obtain rfl := Fin.eq_zero i
  exact projectionValue 2 xs

theorem exact_AdmittedConstructorFrameImage : AdmittedConstructorFrameImage := by
  intro scalar least H B α Γ src dst bare q r qctx rctx qty rty raw selected goal srcAddr dstAddr accepted use
  let seed := stackMatrixFrameSeed H
  let C := cursorSeed seed
  obtain ⟨checked,live⟩ := (exact_AdmittedFrameInstance scalar least seed B α Γ src dst bare q r).mp accepted
  obtain ⟨core,guard⟩ := (exact_FrameInstancePositive scalar (frameInstanceCore least C)
    B α Γ src dst bare q r).mp live
  have carrier := resultGuard scalar (frameTerm src dst bare) q r guard
  change D B Γ (graph3 (frameInstanceCore least C) (suc z) (frameTerm src dst bare) q r) at core
  apply programCases C ![bare,raw] goal
  intro β j Δ image keep ran
  have before := renameInto srcAddr j Δ keep
  have after := renameInto dstAddr j Δ keep
  have tested := renameInto core j Δ keep
  have valid := renameInto checked j Δ keep
  have scalarRun := renameInto carrier j Δ keep
  simp only [addressReportRename] at before after
  simp only [binaryInputsRename] at ran
  simp only [graph3Rename,frameRename,sucRelabel,zRelabel] at tested
  simp only [programRename,oneRename,frameRename,sucRelabel,zRelabel] at valid
  simp only [unaryRename,sucRelabel,zRelabel] at scalarRun
  let s := src.relabel j
  let d := dst.relabel j
  let e := bare.relabel j
  let n := raw.relabel j
  let v := selected.relabel j
  obtain ⟨contextEq,destinationEq,typeEq,readL⟩ :=
    (exact_FrameInstanceReports least C B β Δ s d e (q.relabel j) (r.relabel j)
      (qctx.relabel j) (rctx.relabel j) (qty.relabel j) (rty.relabel j) n v image before after ran).mp tested
  have matrix := (exact_MatrixCursorAgreement H B β Δ e n image).mp ran
  exact use β j Δ image keep contextEq destinationEq typeEq valid scalarRun matrix readL

#print axioms exact_AdmittedConstructorFrameImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesAdmittedFrameProofV1
