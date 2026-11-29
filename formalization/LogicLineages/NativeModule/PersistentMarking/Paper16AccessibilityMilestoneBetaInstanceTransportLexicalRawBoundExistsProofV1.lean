module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawBoundExistsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalTwoDeletionInternalVariableArithmeticProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawBoundExistsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans addSucc cancelSuc)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.SourceComputabilityCompletion.OriginalTwoDeletionInternalVariableArithmeticProof (compareCases)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftProofV1 (exact_OpenUnitZeroShift)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportProofV1 (exact_MatrixTermReportCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixInstalledShiftProofV1 (exact_OpenInstalledMatrixShiftReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceShift lexicalInstanceSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonRunsProofV1 (exact_OpenLexicalSingletonRuns)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawBoundExistsTargetsV1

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


set_option maxHeartbeats 760000 in
theorem exact_OpenLexicalRawBoundExists : OpenLexicalRawBoundExists := by
  intro F Decl TV HV B α Γ arg depth ty index goal V H valid use
  apply compareCases index depth goal
  · let before := ltF index depth
    let Δ := before :: Γ
    have prior : D B Δ before := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have run := (exact_OpenLexicalSingletonRuns H B α Δ arg depth ty index).1 prior
    have keep : ∀ f ∈ Γ, f.relabel id ∈ Δ := by
      intro f mem
      simpa only [renameIdentity] using List.mem_cons_of_mem before mem
    simpa only [renameIdentity] using use α id Δ (namedTerm 1 ty index) keep
      (by simpa only [Term.relabel_id] using run)
  · let equal := eqn index depth
    let Δ := equal :: Γ
    have atDepth : D B Δ equal := ⟨Derivation.hypothesis List.mem_cons_self⟩
    apply exact_MatrixTermReportCases matrixShiftBound B α Δ depth z arg goal
    intro β j Θ _ image keep _ _ matrix
    let d := depth.relabel j
    let a := arg.relabel j
    let i := index.relabel j
    let t := ty.relabel j
    have aOK := renameInto (withHyp valid equal) j Θ keep
    have same : D B Θ (eqn i d) := by
      simpa only [equal,eqnRelabel] using renameInto atDepth j Θ keep
    simp only [unaryRename,sucRelabel,zRelabel] at aOK
    simp only [zRelabel] at matrix
    have shifted := (exact_OpenInstalledMatrixShiftReport V (exact_LexicalInstanceHeaders F Decl TV HV)
      B β Θ a d (suc image) aOK).mpr matrix
    have hit := (exact_OpenLexicalSingletonRuns H B β Θ a d t i).2.2 image same shifted
      (neutralAtZero F Decl TV HV a d image aOK shifted)
    exact use β j Θ image (fun f mem => keep f (List.mem_cons_of_mem equal mem)) hit
  · let after := ltF depth index
    let Δ := after :: Γ
    have past : D B Δ after := ⟨Derivation.hypothesis List.mem_cons_self⟩
    apply orderCases Δ depth index goal past
    intro β j Θ gap keep equal
    let d := depth.relabel j
    let a := arg.relabel j
    let i := index.relabel j
    let t := ty.relabel j
    let idx := OrdinaryArithmetic.addTerm d gap
    have bound := renameInto past j Θ keep
    simp only [after,orderRename] at bound
    have changed := equal.map (fun e => trans (symm e) (addSucc d gap))
    have hit := (exact_OpenLexicalSingletonRuns H B β Θ a d t i).2.1 idx bound changed
    exact use β j Θ (namedTerm 1 t idx) (fun f mem => keep f (List.mem_cons_of_mem after mem)) hit

#print axioms exact_OpenLexicalRawBoundExists

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawBoundExistsProofV1
