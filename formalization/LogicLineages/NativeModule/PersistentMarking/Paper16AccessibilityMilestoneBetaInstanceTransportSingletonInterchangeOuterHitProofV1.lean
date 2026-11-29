module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeOuterHitTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledGapCancellationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeOuterHitProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn sucRelabel eqnRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans congSuc cancelSuc)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalControlGraphSupportProof (valueUnique programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneCarrierShapeTargetsV2 (HeaderedSyntaxLeaf)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1 (exact_OpenLexicalSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledGapCancellationProofV1 (exact_OpenInstalledGapCancellation)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1 (exact_OpenInstalledMatrixShiftReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1 (exact_MatrixTermReportCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1 (exact_OpenUnitZeroShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeRunsProofV1
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeOuterHitTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem neutralAtZero (F Decl TV HV : Program 1) (arg depth image : OTerm α)
    (valid : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg))
    (shift : D B Γ (programGraph (lexicalInstanceShift F Decl TV HV) (suc image) ![arg,depth])) :
    D B Γ ((eqn depth z).imp (eqn arg image)) := by
  let O := eqn depth z
  let Δ := O :: Γ
  let H := lexicalInstanceShift F Decl TV HV
  have zero : D B Δ O := ⟨Derivation.hypothesis List.mem_cons_self⟩
  have old : D B Δ (programGraph H (suc image) ![arg,z]) := by
    apply inputsTransport H (suc image) ![arg,depth] ![arg,z] _ (withHyp shift O)
    intro i
    exact Fin.cases ⟨refl _⟩ (Fin.cases zero (fun k => Fin.elim0 k)) i
  have unchanged := exact_OpenUnitZeroShift (structuralSyntax (annType F Decl) TV HV) TV B α Δ
    arg (withHyp valid O)
  have same := (valueUnique H (suc arg) (suc image) ![arg,z] unchanged old).map cancelSuc
  exact same.map Derivation.implicationIntroduction

private theorem compareShifts (F Decl TV HV : Program 1)
    (outside inside mapped amount depth ty first left second right low high : OTerm α)
    (valid : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) outside))
    (bounded : D B Γ (ltF depth (suc amount)))
    (runs : SingletonInterchangeRuns (lexicalInstanceShift F Decl TV HV) B Γ
      outside inside mapped amount (suc amount) depth (namedTerm 1 ty (suc amount)) first left second right)
    (lo : D B Γ (programGraph (lexicalInstanceShift F Decl TV HV) (suc low) ![outside,amount]))
    (hi : D B Γ (programGraph (lexicalInstanceShift F Decl TV HV) (suc high) ![outside,suc amount])) :
    D B Γ (eqn left right) := by
  let H := lexicalInstanceShift F Decl TV HV
  let raw := namedTerm 1 ty (suc amount)
  let lowered := namedTerm 1 ty amount
  have inner := exact_MatrixValueAtBound (boundInstance H) B α Γ inside depth ty (suc amount) lowered
    ((exact_OpenLexicalSingletonRuns H B α Γ inside depth ty (suc amount)).2.1 amount bounded ⟨refl _⟩)
  have outerLo := exact_MatrixValueAtBound (boundInstance H) B α Γ outside amount ty amount low
    ((exact_OpenLexicalSingletonRuns H B α Γ outside amount ty amount).2.2 low ⟨refl _⟩ lo
      (neutralAtZero F Decl TV HV outside amount low valid lo))
  have outerHi := exact_MatrixValueAtBound (boundInstance H) B α Γ outside (suc amount) ty (suc amount) high
    ((exact_OpenLexicalSingletonRuns H B α Γ outside (suc amount) ty (suc amount)).2.2 high ⟨refl _⟩ hi
      (neutralAtZero F Decl TV HV outside (suc amount) high valid hi))
  have contract := exact_OpenInstalledGapCancellation (lexicalInstanceSyntax F Decl TV HV)
    (exact_LexicalInstanceHeaders F Decl TV HV) B α Γ outside mapped amount depth high low valid bounded hi lo
  obtain ⟨lhs⟩ := exact_SingletonObservedTwoPass H inside outside depth amount raw first left lowered low
    runs.inner runs.outsideAfter inner outerLo
  obtain ⟨rhs⟩ := exact_SingletonObservedTwoPass H outside mapped (suc amount) depth raw second right high low
    runs.outsideBefore runs.mappedAfter outerHi contract
  exact ⟨trans lhs (symm rhs)⟩

private theorem renameRuns {β : Type} (F Decl TV HV : Program 1)
    (outside inside mapped amount depth ty first left second right : OTerm α)
    (runs : SingletonInterchangeRuns (lexicalInstanceShift F Decl TV HV) B Γ
      outside inside mapped amount (suc amount) depth (namedTerm 1 ty (suc amount)) first left second right)
    (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
    SingletonInterchangeRuns (lexicalInstanceShift F Decl TV HV) B Δ
      (outside.relabel j) (inside.relabel j) (mapped.relabel j) (amount.relabel j) (suc (amount.relabel j))
      (depth.relabel j) (namedTerm 1 (ty.relabel j) (suc (amount.relabel j)))
      (first.relabel j) (left.relabel j) (second.relabel j) (right.relabel j) := by
  constructor
  · simpa only [matrixColumnReportRename,sucRelabel,namedRename]
      using renameInto runs.inner j Δ keep
  · simpa only [matrixColumnReportRename,sucRelabel,namedRename]
      using renameInto runs.outsideAfter j Δ keep
  · simpa only [matrixColumnReportRename,sucRelabel,namedRename]
      using renameInto runs.outsideBefore j Δ keep
  · simpa only [matrixColumnReportRename,sucRelabel,namedRename]
      using renameInto runs.mappedAfter j Δ keep

set_option maxHeartbeats 760000 in
theorem exact_OpenLexicalSingletonInterchangeOuterHit : OpenLexicalSingletonInterchangeOuterHit := by
  intro F Decl TV HV B α Γ outside inside mapped amount depth ty first left second right valid bounded runs
  let V := lexicalInstanceSyntax F Decl TV HV
  let H := lexicalInstanceShift F Decl TV HV
  let goal := eqn left right
  apply exact_MatrixTermReportCases matrixShiftBound B α Γ amount z outside goal
  intro β j Δ _ low keep _ _ lowMatrix
  have validJ := renameInto valid j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at validJ
  have lowShift := (exact_OpenInstalledMatrixShiftReport V (exact_LexicalInstanceHeaders F Decl TV HV)
    B β Δ (outside.relabel j) (amount.relabel j) (suc low) validJ).mpr (by
      simpa only [matrixShiftValue,zRelabel] using lowMatrix)
  apply exact_MatrixTermReportCases matrixShiftBound B β Δ (suc (amount.relabel j)) z
    (outside.relabel j) (goal.relabel j)
  intro γ k Θ _ high stay _ _ highMatrix
  let n := k ∘ j
  have keepN : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  have validN := renameInto valid n Θ keepN
  simp only [unaryRename,sucRelabel,zRelabel] at validN
  have lo := renameInto lowShift k Θ stay
  simp only [programRename,binaryInputsRename,sucRelabel,Term.relabel_relabel] at lo
  have hi := (exact_OpenInstalledMatrixShiftReport V (exact_LexicalInstanceHeaders F Decl TV HV)
    B γ Θ (outside.relabel n) (suc (amount.relabel n)) (suc high) validN).mpr (by
      simpa only [matrixShiftValue,n,Term.relabel_relabel,sucRelabel,zRelabel] using highMatrix)
  have boundN := renameInto bounded n Θ keepN
  simp only [orderRename,sucRelabel] at boundN
  have result := compareShifts F Decl TV HV (outside.relabel n) (inside.relabel n)
    (mapped.relabel n) (amount.relabel n) (depth.relabel n) (ty.relabel n) (first.relabel n)
    (left.relabel n) (second.relabel n) (right.relabel n) (low.relabel k) high validN boundN
    (renameRuns F Decl TV HV outside inside mapped amount depth ty first left second right runs n Θ keepN) lo hi
  simpa only [n,goal,formulaRelabelComposition,eqnRelabel,Term.relabel_relabel] using result

#print axioms exact_OpenLexicalSingletonInterchangeOuterHit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonInterchangeOuterHitProofV1
