module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinPositiveTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinPositiveProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (projectionValue valueUnique zeroSuccessorCases)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (joinRequirements after needPredecessor)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportTargetsV1 (lexicalJoinReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinPositiveTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem movePair (out l r l' r' : OTerm α)
    (el : D B Γ (eqn l l')) (er : D B Γ (eqn r r'))
    (g : D B Γ (graph2 joinRequirements out l r)) :
    D B Γ (graph2 joinRequirements out l' r') := by
  unfold graph2 at g ⊢
  apply inputsTransport joinRequirements out (Fin.cons l (Fin.cons r Fin.elim0))
    (Fin.cons l' (Fin.cons r' Fin.elim0)) _ g
  intro i
  exact Fin.cases el (Fin.cases er (fun j => Fin.elim0 j)) i

private theorem leftZero (r : OTerm α) : D B Γ (graph2 joinRequirements z z r) := by
  let xs : Fin 2 → OTerm α := Fin.cons z (Fin.cons r Fin.elim0)
  exact zeroBranchIntro (.projection 0) (constantZero 2) _ z xs
    (projectionValue 0 xs) (constantZeroValue xs)

private theorem rightZero (l : OTerm α) : D B Γ (graph2 joinRequirements z (suc l) z) := by
  let xs : Fin 2 → OTerm α := Fin.cons (suc l) (Fin.cons z Fin.elim0)
  let payload : Program 2 := .composition append ![needPredecessor (.projection 0),needPredecessor (.projection 1)]
  let positive := after .succ payload
  have inner : D B Γ (programGraph (branch (.projection 1) (constantZero 2) positive) z xs) :=
    zeroBranchIntro (.projection 1) (constantZero 2) positive z xs (projectionValue 1 xs) (constantZeroValue xs)
  exact successorBranchIntro (.projection 0) (constantZero 2) (branch (.projection 1) (constantZero 2) positive) z l xs
    (projectionValue 0 xs) inner

private theorem impossible (a b n : OTerm α) (goal : Formula α)
    (hit : D B Γ (graph2 joinRequirements (suc n) a b))
    (zero : D B Γ (graph2 joinRequirements z a b)) : D B Γ goal := by
  obtain ⟨e⟩ := valueUnique joinRequirements (suc n) z (Fin.cons a (Fin.cons b Fin.elim0)) hit zero
  exact ⟨Derivation.explosion (sucNeZeroApply e)⟩

set_option maxHeartbeats 570000 in
theorem exact_OpenLexicalJoinPositive : OpenLexicalJoinPositive := by
  intro B α Γ left right joined goal observed use
  apply zeroSuccessorCases Γ left goal
  · let H := eqn left z
    have equal : D B (H :: Γ) H := ⟨Derivation.hypothesis List.mem_cons_self⟩
    exact impossible left right joined goal (withHyp observed H)
      (movePair z z right left right (equal.map symm) ⟨refl _⟩ (leftZero right))
  · intro β j Δ l keep h
    let s := left.relabel j
    let t := right.relabel j
    let u := joined.relabel j
    have actual := renameInto observed j Δ keep
    simp only [graph2Rename,sucRelabel] at actual
    apply zeroSuccessorCases Δ t (goal.relabel j)
    · let H := eqn t z
      have equal : D B (H :: Δ) H := ⟨Derivation.hypothesis List.mem_cons_self⟩
      exact impossible s t u (goal.relabel j) (withHyp actual H)
        (movePair z (suc l) z s t ((withHyp h H).map symm) (equal.map symm) (rightZero l))
    · intro γ k Ξ r keep' e
      have leftEq := renameInto h k Ξ keep'
      simp only [ID1Completion.InternalTagArithmeticSyntaxProof.eqnRelabel,sucRelabel] at leftEq
      have joined' := renameInto actual k Ξ keep'
      simp only [graph2Rename,sucRelabel] at joined'
      have active := movePair (suc (u.relabel k)) (s.relabel k) (t.relabel k) (suc (l.relabel k)) (suc r)
        leftEq e joined'
      have retain : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ξ := by
        intro f mem
        exact (formulaRelabelComposition j k f) ▸ keep' (f.relabel j) (keep f mem)
      rw [formulaRelabelComposition]
      apply use γ (k ∘ j) Ξ (l.relabel k) r retain
      · simpa only [s,Term.relabel_relabel] using leftEq
      · simpa only [t,Term.relabel_relabel] using e
      · simpa only [lexicalJoinReport,u,Term.relabel_relabel] using active

#print axioms exact_OpenLexicalJoinPositive

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinPositiveProofV1
