module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonHitTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftHitNaturalityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonHitProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open ID1Completion.InternalAdditionLawsProof (leftZero associativity congAddLeft)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF addRelabel)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc z)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1 (exact_OpenLexicalSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftCasesProofV1
  (exact_OpenLexicalShiftCases exact_OpenLexicalShiftNeutralAtZero)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftHitNaturalityProofV1 (exact_OpenLexicalShiftHitNaturality)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound matrixShiftValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftBoundOpenProofV1 (exact_OpenMatrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageBoundProofV1 (exact_MatrixValueAtBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeTargetsV1 (matrixPass)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassTargetsV1 (MatrixInterchangeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangePassProofV1 (exact_OpenMatrixPassCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInterchangeCompareProofV1
  (exact_MatrixInterchangeCompare matrixInterchangeReportsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonHitTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem compareCandidates (F Decl TV HV : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 1)
    (arg offset step binder ty li lo ri ro lower higher twice : OTerm α)
    (valid : D B Γ (unary (lexicalInstanceSyntax F Decl TV HV) (suc z) arg))
    (actual : MatrixInterchangeReports true matrixShiftBound
      (boundInstance (lexicalInstanceShift F Decl TV HV)) (boundInstance (lexicalInstanceShift F Decl TV HV)) matrixShiftBound
      B Γ (namedTerm 1 ty (OrdinaryArithmetic.addTerm offset binder))
      step arg arg step z (OrdinaryArithmetic.addTerm offset step) offset z binder li lo ri ro)
    (lowerRun : D B Γ (programGraph (lexicalInstanceShift F Decl TV HV) (suc lower)
      ![arg,OrdinaryArithmetic.addTerm offset binder]))
    (higherRun : D B Γ (programGraph (lexicalInstanceShift F Decl TV HV) (suc higher)
      ![arg,OrdinaryArithmetic.addTerm (OrdinaryArithmetic.addTerm offset step) binder]))
    (middle : D B Γ (matrixPass true matrixShiftBound step z binder lower twice)) :
    D B Γ (eqn lo ro) := by
  let H := lexicalInstanceShift F Decl TV HV
  let low := OrdinaryArithmetic.addTerm offset binder
  let high := OrdinaryArithmetic.addTerm (OrdinaryArithmetic.addTerm offset step) binder
  let cut := OrdinaryArithmetic.addTerm z binder
  let movedIndex := OrdinaryArithmetic.addTerm low step
  have same : Derivation B Γ (eqn movedIndex high) :=
    trans (associativity offset binder step)
      (trans (congAddLeft offset (commutativity binder step)) (symm (associativity offset step binder)))
  have weak : D B Γ (ltF cut (suc low)) :=
    (rightWeakAdd offset binder).map (orderLeft (suc low) (symm (leftZero binder)))
  have shifted := exact_MatrixValueAtBound matrixShiftBound B α Γ step cut ty low (namedTerm 1 ty movedIndex)
    ((exact_OpenMatrixShiftBound B α Γ step cut ty low).2 weak)
  have hitHigher := exact_MatrixValueAtBound (boundInstance H) B α Γ arg high ty movedIndex higher
    ((exact_OpenLexicalSingletonRuns H B α Γ arg high ty movedIndex).2.2 higher ⟨same⟩ higherRun
      (exact_OpenLexicalShiftNeutralAtZero F Decl TV HV B α Γ arg high higher valid higherRun))
  have hitLower := exact_MatrixValueAtBound (boundInstance H) B α Γ arg low ty low lower
    ((exact_OpenLexicalSingletonRuns H B α Γ arg low ty low).2.2 lower ⟨refl low⟩ lowerRun
      (exact_OpenLexicalShiftNeutralAtZero F Decl TV HV B α Γ arg low lower valid lowerRun))
  have physical := inputsTransport matrixShiftValue (suc twice) ![step,cut,lower] ![step,binder,lower]
    (fun i => Fin.cases ⟨refl step⟩ (Fin.cases ⟨leftZero binder⟩
      (Fin.cases ⟨refl lower⟩ (fun k => Fin.elim0 k))) i) middle
  have equal := exact_OpenLexicalShiftHitNaturality F Decl TV HV B α Γ arg offset step binder lower twice higher
    valid lowerRun physical higherRun
  exact exact_MatrixInterchangeCompare true matrixShiftBound (boundInstance H) (boundInstance H) matrixShiftBound
    B α Γ (namedTerm 1 ty low) step arg arg step z (OrdinaryArithmetic.addTerm offset step) offset z binder
    li lo ri ro (namedTerm 1 ty movedIndex) higher lower twice actual
    ⟨shifted,hitHigher,hitLower,middle⟩ (equal.map symm)

set_option maxHeartbeats 760000 in
theorem exact_OpenLexicalShiftSingletonHit : OpenLexicalShiftSingletonHit := by
  intro F Decl TV HV B α Γ arg offset step binder ty li lo ri ro H valid actual
  let goal := eqn lo ro
  apply exact_OpenLexicalShiftCases F Decl TV HV B α Γ arg (OrdinaryArithmetic.addTerm offset binder) goal valid
  intro β j Δ lower keep lowerRun
  have validJ := renameInto valid j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at validJ
  apply exact_OpenLexicalShiftCases F Decl TV HV B β Δ (arg.relabel j)
    (OrdinaryArithmetic.addTerm (OrdinaryArithmetic.addTerm (offset.relabel j) (step.relabel j)) (binder.relabel j))
    (goal.relabel j) validJ
  intro γ k Θ higher stay higherRun
  let n := k ∘ j
  have keepN : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  rw [formulaRelabelComposition]
  apply exact_OpenMatrixPassCases true matrixShiftBound B γ Θ (step.relabel n) z (binder.relabel n)
    (lower.relabel k) (goal.relabel n)
  intro δ ell Ω twice last middle
  let m := ell ∘ n
  have keepM : ∀ f ∈ Γ, f.relabel m ∈ Ω := by
    intro f mem
    simpa only [m,formulaRelabelComposition] using last _ (keepN f mem)
  have validM := renameInto valid m Ω keepM
  simp only [unaryRename,sucRelabel,zRelabel] at validM
  have lowN := renameInto lowerRun k Θ stay
  have lowM := renameInto lowN ell Ω last
  simp only [programRename,binaryInputsRename,sucRelabel,addRelabel,Term.relabel_relabel] at lowM
  have highM := renameInto higherRun ell Ω last
  simp only [programRename,binaryInputsRename,sucRelabel,addRelabel,Term.relabel_relabel] at highM
  have original := matrixInterchangeReportsRename true matrixShiftBound (boundInstance H) (boundInstance H) matrixShiftBound
    (namedTerm 1 ty (OrdinaryArithmetic.addTerm offset binder)) step arg arg step z
    (OrdinaryArithmetic.addTerm offset step) offset z binder li lo ri ro m keepM actual
  simp only [namedRename,addRelabel,zRelabel] at original
  have result := compareCandidates F Decl TV HV (arg.relabel m) (offset.relabel m) (step.relabel m)
    (binder.relabel m) (ty.relabel m) (li.relabel m) (lo.relabel m) (ri.relabel m) (ro.relabel m)
    (lower.relabel (ell ∘ k)) (higher.relabel ell) twice validM original lowM highM (by
      simpa only [m,n,zRelabel,Term.relabel_relabel] using middle)
  simpa only [goal,eqnRelabel,m,formulaRelabelComposition,Term.relabel_relabel] using result

#print axioms exact_OpenLexicalShiftSingletonHit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalShiftSingletonHitProofV1
