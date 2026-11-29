module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestPredecessorProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (binaryRecover unaryValue)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalControlGraphSupportProof
  (programRename projectionValue outputTransport headTransport valueUnique zeroSuccessorCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestPredecessorProof (predecessorSuccessor)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1 (requirementDischarge discharged)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaRowProofV1 (exact_OpenLexicalLambdaRequirementRow)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def dischargeRun : Program 2 :=
  .composition requirementDischarge ![needPredecessor (.projection 0),.projection 1]

private theorem rowWithChild (old binder result : OTerm α)
    (row : D B Γ (lexicalLambdaRow result (suc old) binder)) :
    D B Γ (discharged old binder result) := by
  let xs : Fin 2 → OTerm α := ![suc old,binder]
  have tape : (Fin.cons (suc old) (Fin.cons binder Fin.elim0) : Fin 2 → OTerm α) = xs := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  change D B Γ (programGraph dischargeRequirements result
    (Fin.cons (suc old) (Fin.cons binder Fin.elim0))) at row
  rw [tape] at row
  have positive : D B Γ (programGraph dischargeRun result xs) :=
    successorBranchElim (.projection 0) (constantZero 2) dischargeRun result old xs
      (projectionValue 0 xs) row
  have oldTape : D B Γ (programGraph (needPredecessor (.projection 0)) old xs) :=
    unaryValue predecessor (.projection 0) old (suc old) xs (predecessorSuccessor old) (projectionValue 0 xs)
  exact binaryRecover requirementDischarge (needPredecessor (.projection 0)) (.projection 1)
    result old binder xs positive oldTape (projectionValue 1 xs)

private theorem rowWithoutChild (binder need : OTerm α)
    (row : D B Γ (lexicalLambdaRow (suc need) z binder)) :
    D B Γ (⊥ : Formula α) := by
  let xs : Fin 2 → OTerm α := ![z,binder]
  have tape : (Fin.cons z (Fin.cons binder Fin.elim0) : Fin 2 → OTerm α) = xs := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i
  change D B Γ (programGraph dischargeRequirements (suc need) (Fin.cons z (Fin.cons binder Fin.elim0))) at row
  rw [tape] at row
  have bad : D B Γ (programGraph (constantZero 2) (suc need) xs) :=
    zeroBranchElim (.projection 0) (constantZero 2) dischargeRun (suc need) xs
      (projectionValue 0 xs) row
  obtain ⟨same⟩ := valueUnique (constantZero 2) (suc need) z xs bad (constantZeroValue xs)
  exact ⟨sucNeZeroApply same⟩

set_option maxHeartbeats 640000 in
theorem exact_OpenLexicalLambdaRequirementChild : OpenLexicalLambdaRequirementChild := by
  intro F Ann AnnArgs DeclArgs B α Γ dom child need goal Req parent next
  apply programCases Req ![child] goal
  intro β j Δ value keep childRun
  rw [inputsRename] at childRun
  have parent' := renameInto parent j Δ keep
  simp only [unaryRename,sucRelabel,lambdaRename] at parent'
  let d := dom.relabel j
  let q := child.relabel j
  let n := need.relabel j
  have row := (exact_OpenLexicalLambdaRequirementRow F Ann AnnArgs DeclArgs B β Δ d q value (suc n) childRun).mp parent'
  apply zeroSuccessorCases Δ value (goal.relabel j)
  · let e := eqn value z
    have equal : D B (e :: Δ) e := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have bad : D B (e :: Δ) (lexicalLambdaRow (suc n) z d) :=
      headTransport dischargeRequirements (suc n) value z ![d] equal (withHyp row e)
    exact (rowWithoutChild d n bad).map Derivation.explosion
  · intro γ k Θ old stay eq
    let jk := k ∘ j
    have survives : ∀ f ∈ Γ, f.relabel jk ∈ Θ := by
      intro f mem
      simpa only [jk,formulaRelabelComposition] using stay _ (keep f mem)
    have act := renameInto childRun k Θ stay
    have seen := renameInto row k Θ stay
    simp only [programRename,inputsRename,Term.relabel_relabel] at act
    simp only [lexicalLambdaRow,graph2Rename,sucRelabel,d,n,Term.relabel_relabel] at seen
    have childActual : D B Θ (unary Req (suc old) (child.relabel jk)) :=
      outputTransport Req (value.relabel k) (suc old) ![child.relabel jk] eq act
    have parentActual : D B Θ (lexicalLambdaRow (suc (need.relabel jk)) (suc old) (dom.relabel jk)) :=
      headTransport dischargeRequirements (suc (need.relabel jk)) (value.relabel k) (suc old)
        ![dom.relabel jk] eq seen
    rw [formulaRelabelComposition]
    exact next γ jk Θ old survives childActual (rowWithChild old (dom.relabel jk) (suc (need.relabel jk)) parentActual)

#print axioms exact_OpenLexicalLambdaRequirementChild

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaChildProofV1
