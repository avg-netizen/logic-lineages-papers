module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalStrongInduction (below lift)
open ID1Completion.InternalStrongInductionProof (strongInduction)
open ID1Completion.InternalStrongInductionSyntaxProof (belowRename belowElimSyntax)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding sucSubst zSubst varBind)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (termRelabelAsSubst formulaRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalApplicationCertificateConstructors (graph2 graph3)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendTargetsV1

attribute [local irreducible] programGraph

private theorem clauseSubst {α β : Type}
    (left right joined ctx : OTerm α) (ts : α → OTerm β) :
    (lexicalAppend left right joined ctx).subst (fun a => emb (ts a)) =
    lexicalAppend (left.subst ts) (right.subst ts) (joined.subst ts) (ctx.subst ts) := by
  simp only [lexicalAppend,requirementsHold,requirementAppend,impSubst,conjunctionSubst,
    graph2,programSubst,consTermSubst,emptySubst,sucSubst,zSubst]

theorem lexicalAppendRename {α β : Type} (left right joined ctx : OTerm α) (j : α → β) :
    (lexicalAppend left right joined ctx).relabel j =
      lexicalAppend (left.relabel j) (right.relabel j) (joined.relabel j) (ctx.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (lexicalAppend left right joined ctx).subst (fun a => emb (.var (j a))) = _
  rw [clauseSubst]
  simp only [← termRelabelAsSubst]

private theorem atRawSubst {α β : Type}
    (raw : OTerm α) (ts : α → OTerm β) :
    (lexicalAppendAt raw).subst (fun a => emb (ts a)) =
      lexicalAppendAt (raw.subst ts) := by
  unfold lexicalAppendAt
  rw [allBlockSubst,liftedEmbedding]
  simp only [lexicalAppendMatrix,clauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem lexicalAppendAtRename {α β : Type}
    (raw : OTerm α) (j : α → β) :
    (lexicalAppendAt raw).relabel j = lexicalAppendAt (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (lexicalAppendAt raw).subst (fun a => emb (.var (j a))) = _
  rw [atRawSubst]
  simp only [← termRelabelAsSubst]

theorem lexicalAppendBelowRename {α β : Type}
    (raw : OTerm α) (j : α → β) :
    (lexicalAppendBelow raw).relabel j = lexicalAppendBelow (raw.relabel j) := by
  unfold lexicalAppendBelow
  rw [belowRename]
  unfold lexicalAppendPredicate
  rw [lexicalAppendAtRename]
  rfl

private theorem rawPredicateInstantiate {α : Type}  (raw : OTerm α) :
    instantiate (lexicalAppendPredicate) (emb raw) = lexicalAppendAt raw := by
  rw [lexicalAppendPredicate,instantiate,bindEmbedding,atRawSubst]
  simp only [varBind]

private theorem rawPredicateLift {α : Type}  :
    lift (lexicalAppendPredicate (α := α)) = lexicalAppendPredicate (α := α ⊕ Fin 1) := by
  unfold lift lexicalAppendPredicate
  rw [lexicalAppendAtRename]
  rfl

private theorem matrixWitness {α : Type}
    (raw : OTerm α) (v : Fin 3 → OTerm α) :
    (lexicalAppendMatrix raw).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
    lexicalAppend raw (v 0) (v 1) (v 2) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [lexicalAppendMatrix,clauseSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_LexicalAppendAtIntro (raw : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 3 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (lexicalAppend (raw.relabel j)
        (v 0) (v 1) (v 2))) :
    D B Γ (lexicalAppendAt raw) := by
  let β := α ⊕ Fin 3
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 3 → OTerm β := fun i => .var (.inr i)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩
  exact introduction B α 3 Γ (lexicalAppendMatrix raw) (step β j Δ v keep)

theorem exact_LexicalAppendAtUse
    (raw : OTerm α) (v : Fin 3 → OTerm α) (held : D B Γ (lexicalAppendAt raw)) :
    D B Γ (lexicalAppend raw (v 0) (v 1) (v 2)) := by
  obtain ⟨d⟩ := elimination B α 3 Γ (lexicalAppendMatrix raw) (fun i => emb (v i)) held
  rw [matrixWitness] at d
  exact ⟨d⟩

theorem exact_LexicalAppendEarlier (raw child : OTerm α)
    (smaller : D B Γ (ltF child raw))
    (earlier : D B Γ (lexicalAppendBelow raw)) : D B Γ (lexicalAppendAt child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨before⟩ := smaller
  have point := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (lexicalAppendPredicate)) (emb child)) at point
  rw [belowElimSyntax,rawPredicateInstantiate] at point
  exact ⟨Derivation.implicationElimination point before⟩

theorem exact_LexicalAppendInduction (step : LexicalAppendStep) : OpenLexicalAppend := by
  intro B α Γ raw
  let θ : Formula (α ⊕ Fin 1) := lexicalAppendPredicate
  have localStep : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B
      (below (lift (lexicalAppendPredicate (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (lexicalAppendAt (.var (.inr 0)))
    rw [rawPredicateLift]
    exact step B (α ⊕ Fin 1) _ (.var (.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨forAll⟩ := strongInduction θ localStep
  have result := Derivation.universalElimination (emb raw) forAll
  change Derivation B Γ (instantiate (lexicalAppendPredicate) (emb raw)) at result
  rw [rawPredicateInstantiate] at result
  exact ⟨result⟩

#print axioms exact_LexicalAppendAtIntro
#print axioms exact_LexicalAppendAtUse
#print axioms exact_LexicalAppendEarlier
#print axioms exact_LexicalAppendInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalAppendScopeProofV1
