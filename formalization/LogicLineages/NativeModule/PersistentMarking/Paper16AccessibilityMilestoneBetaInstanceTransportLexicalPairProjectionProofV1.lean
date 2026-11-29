module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairProjectionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 pairOf)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationCertificateConstructorsSupportProof (unaryValue binaryValue pairLeft pairRight)
open ID1Completion.InternalPairing (pairing)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1 (after)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRankTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem pairCases {arity : Nat} (L R : Program arity) (xs : Fin arity → OTerm α)
    (goal : Formula α)
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (left right row : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (programGraph L left (fun i => (xs i).relabel j)) →
      D B Δ (programGraph R right (fun i => (xs i).relabel j)) →
      D B Δ (graph2 pairing row left right) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply programCases L xs goal
  intro β j Δ l keep first
  apply programCases R (fun i => (xs i).relabel j) (goal.relabel j)
  intro γ k Θ r stay last
  let jk := k ∘ j
  have retain : ∀ p ∈ Γ, p.relabel jk ∈ Θ := by
    intro p mem
    simpa only [jk,formulaRelabelComposition] using stay _ (keep p mem)
  rw [formulaRelabelComposition]
  apply programCases pairing ![l.relabel k,r] (goal.relabel jk)
  intro δ m Ξ row keep' actual
  let join := m ∘ jk
  have persists : ∀ p ∈ Γ, p.relabel join ∈ Ξ := by
    intro p mem
    simpa only [join,formulaRelabelComposition] using keep' _ (retain p mem)
  have a := renameInto (renameInto first k Θ stay) m Ξ keep'
  have b := renameInto last m Ξ keep'
  simp only [programRename,Term.relabel_relabel,Function.comp_assoc] at a b
  rw [binaryInputsRename] at actual
  let u := (l.relabel k).relabel m
  let v := r.relabel m
  have tape : (Fin.cons u (Fin.cons v Fin.elim0) : Fin 2 → OTerm δ) = ![u,v] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun p => Fin.elim0 p)) i
  have pair : D B Ξ (graph2 pairing row u v) := by
    change D B Ξ (programGraph pairing row (Fin.cons u (Fin.cons v Fin.elim0)))
    rw [tape]
    exact actual
  have result := next δ join Ξ u v row persists
    (by simpa only [u,join,jk,Term.relabel_relabel,Function.comp_assoc] using a)
    (by simpa only [v,join,jk,Term.relabel_relabel,Function.comp_assoc] using b) pair
  simpa only [join,formulaRelabelComposition] using result

private theorem projected {arity : Nat} (term : Bool) (L R : Program arity)
    (xs : Fin arity → OTerm α) (left right row : OTerm α)
    (hl : D B Γ (programGraph L left xs)) (hr : D B Γ (programGraph R right xs))
    (pair : D B Γ (graph2 pairing row left right)) :
    D B Γ (programGraph (after (lexicalColumn term) (pairOf L R))
      (if term then left else right) xs) := by
  have both : D B Γ (programGraph (pairOf L R) row xs) :=
    binaryValue pairing L R row left right xs pair hl hr
  cases term
  · exact unaryValue _ _ right row xs (pairRight row left right pair) both
  · exact unaryValue _ _ left row xs (pairLeft row left right pair) both

set_option maxHeartbeats 560000 in
theorem exact_NativePairProjection : NativePairProjection := by
  intro term arity L R B α Γ xs value
  let stage := lexicalColumnStage term L R
  let P := after (lexicalColumn term) (pairOf L R)
  constructor
  · intro observed
    apply pairCases L R xs (programGraph stage value xs)
    intro β j Δ left right row keep hL hR hpair
    let ys : Fin arity → OTerm β := fun i => (xs i).relabel j
    let picked := if term then left else right
    have both := projected term L R ys left right row hL hR hpair
    have original := renameInto observed j Δ keep
    rw [programRename] at original ⊢
    have same := valueUnique P picked (value.relabel j) ys both original
    have stageReport : D B Δ (programGraph stage picked ys) := by
      cases term <;> assumption
    exact outputTransport stage picked (value.relabel j) ys same stageReport
  · intro observed
    apply pairCases L R xs (programGraph P value xs)
    intro β j Δ left right row keep hL hR hpair
    let ys : Fin arity → OTerm β := fun i => (xs i).relabel j
    let picked := if term then left else right
    have both := projected term L R ys left right row hL hR hpair
    have original := renameInto observed j Δ keep
    rw [programRename] at original ⊢
    have stageReport : D B Δ (programGraph stage picked ys) := by
      cases term <;> assumption
    have same := valueUnique stage picked (value.relabel j) ys stageReport original
    exact outputTransport P picked (value.relabel j) ys same both

#print axioms exact_NativePairProjection

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairProjectionProofV1
