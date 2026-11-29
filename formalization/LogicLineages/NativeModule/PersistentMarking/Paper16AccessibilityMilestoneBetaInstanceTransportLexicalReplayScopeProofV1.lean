module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalStrongInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickShapeSyntaxProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayScopeProofV1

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
open NumberedWindowInternalSparseRawTickShapeSyntaxProof (rawConsSubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayTargetsV1

attribute [local irreducible] programGraph

private theorem clauseSubst {α β : Type} (raw binder ctx : OTerm α) (ts : α → OTerm β) :
    (lexicalReplay raw binder ctx).subst (fun a => emb (ts a)) =
    lexicalReplay (raw.subst ts) (binder.subst ts) (ctx.subst ts) := by
  simp only [lexicalReplay,requirementsHold,dischargedHolds,impSubst,conjunctionSubst,
    graph2,graph3,programSubst,consTermSubst,emptySubst,sucSubst,zSubst,rawConsSubst]

theorem lexicalReplayRename {α β : Type} (raw binder ctx : OTerm α) (j : α → β) :
    (lexicalReplay raw binder ctx).relabel j =
      lexicalReplay (raw.relabel j) (binder.relabel j) (ctx.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (lexicalReplay raw binder ctx).subst (fun a => emb (.var (j a))) = _
  rw [clauseSubst]
  simp only [← termRelabelAsSubst]

private theorem atRawSubst {α β : Type}
    (raw : OTerm α) (ts : α → OTerm β) :
    (lexicalReplayAt raw).subst (fun a => emb (ts a)) =
      lexicalReplayAt (raw.subst ts) := by
  unfold lexicalReplayAt
  rw [allBlockSubst,liftedEmbedding]
  simp only [lexicalReplayMatrix,clauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem lexicalReplayAtRename {α β : Type}
    (raw : OTerm α) (j : α → β) :
    (lexicalReplayAt raw).relabel j = lexicalReplayAt (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (lexicalReplayAt raw).subst (fun a => emb (.var (j a))) = _
  rw [atRawSubst]
  simp only [← termRelabelAsSubst]

theorem lexicalReplayBelowRename {α β : Type}
    (raw : OTerm α) (j : α → β) :
    (lexicalReplayBelow raw).relabel j = lexicalReplayBelow (raw.relabel j) := by
  unfold lexicalReplayBelow
  rw [belowRename]
  unfold lexicalReplayPredicate
  rw [lexicalReplayAtRename]
  rfl

private theorem rawPredicateInstantiate {α : Type}  (raw : OTerm α) :
    instantiate (lexicalReplayPredicate) (emb raw) = lexicalReplayAt raw := by
  rw [lexicalReplayPredicate,instantiate,bindEmbedding,atRawSubst]
  simp only [varBind]

private theorem rawPredicateLift {α : Type}  :
    lift (lexicalReplayPredicate (α := α)) = lexicalReplayPredicate (α := α ⊕ Fin 1) := by
  unfold lift lexicalReplayPredicate
  rw [lexicalReplayAtRename]
  rfl

private theorem matrixWitness {α : Type}
    (raw : OTerm α) (v : Fin 2 → OTerm α) :
    (lexicalReplayMatrix raw).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
    lexicalReplay raw (v 0) (v 1) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  rw [he]
  simp only [lexicalReplayMatrix,clauseSubst,witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_LexicalReplayAtIntro (raw : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 2 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (lexicalReplay (raw.relabel j)
        (v 0) (v 1))) :
    D B Γ (lexicalReplayAt raw) := by
  let β := α ⊕ Fin 2
  let j : α → β := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  let v : Fin 2 → OTerm β := fun i => .var (.inr i)
  have keep : ∀ f ∈ Γ, f.relabel j ∈ Δ := fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩
  exact introduction B α 2 Γ (lexicalReplayMatrix raw) (step β j Δ v keep)

theorem exact_LexicalReplayAtUse
    (raw : OTerm α) (v : Fin 2 → OTerm α) (held : D B Γ (lexicalReplayAt raw)) :
    D B Γ (lexicalReplay raw (v 0) (v 1)) := by
  obtain ⟨d⟩ := elimination B α 2 Γ (lexicalReplayMatrix raw) (fun i => emb (v i)) held
  rw [matrixWitness] at d
  exact ⟨d⟩

theorem exact_LexicalReplayEarlier (raw child : OTerm α)
    (smaller : D B Γ (ltF child raw))
    (earlier : D B Γ (lexicalReplayBelow raw)) : D B Γ (lexicalReplayAt child) := by
  obtain ⟨allEarlier⟩ := earlier
  obtain ⟨before⟩ := smaller
  have point := Derivation.universalElimination (emb child) allEarlier
  change Derivation B Γ (instantiate
    ((ltF (.var (.inr 0)) (raw.relabel Sum.inl)).imp (lexicalReplayPredicate)) (emb child)) at point
  rw [belowElimSyntax,rawPredicateInstantiate] at point
  exact ⟨Derivation.implicationElimination point before⟩

theorem exact_LexicalReplayInduction (step : LexicalReplayStep) : OpenLexicalReplay := by
  intro B α Γ raw
  let θ : Formula (α ⊕ Fin 1) := lexicalReplayPredicate
  have localStep : D B (below (lift θ) (.var (.inr 0)) :: Γ.map weaken) θ := by
    change D B
      (below (lift (lexicalReplayPredicate (α := α))) (.var (.inr 0)) :: Γ.map weaken)
      (lexicalReplayAt (.var (.inr 0)))
    rw [rawPredicateLift]
    exact step B (α ⊕ Fin 1) _ (.var (.inr 0)) ⟨Derivation.hypothesis List.mem_cons_self⟩
  obtain ⟨forAll⟩ := strongInduction θ localStep
  have result := Derivation.universalElimination (emb raw) forAll
  change Derivation B Γ (instantiate (lexicalReplayPredicate) (emb raw)) at result
  rw [rawPredicateInstantiate] at result
  exact ⟨result⟩

#print axioms exact_LexicalReplayAtIntro
#print axioms exact_LexicalReplayAtUse
#print axioms exact_LexicalReplayEarlier
#print axioms exact_LexicalReplayInduction

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalReplayScopeProofV1
