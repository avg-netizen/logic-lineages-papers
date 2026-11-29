module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Frozen target SHA-256 a2ff2cf968c35dfe22010884039242edfaddde259ccf7ab0d89d886456cc46c6. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
  (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind zSubst sucSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScalarEdge (windowTape)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowTargetsV1

attribute [local irreducible] programGraph

private theorem vectorSubst1 {α β : Type} (a : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![a] : Fin 1 → OTerm α) i).subst ts) = ![a.subst ts] := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem vectorSubst3 {α β : Type} (a b c : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![a,b,c] : Fin 3 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts,c.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem clauseSubst {α β : Type} (Q : Program 3) (cv : Program 1)
    (binders old new ctx ty q r : OTerm α) (ts : α → OTerm β) :
    (wrappedWindowClause Q cv binders old new ctx ty q r).subst (fun a => emb (ts a)) =
      wrappedWindowClause Q cv (binders.subst ts) (old.subst ts) (new.subst ts)
        (ctx.subst ts) (ty.subst ts) (q.subst ts) (r.subst ts) := by
  simp only [wrappedWindowClause,impSubst,unary,statLambdaWrapGraph,recGraph,windowAt,windowTape,
    programSubst,consTermSubst,emptySubst,vectorSubst1,vectorSubst3,sucSubst,zSubst]

private theorem rowSubst {α β : Type} (Q : Program 3) (cv : Program 1)
    (binders old new : OTerm α) (ts : α → OTerm β) :
    (wrappedWindowRow Q cv binders old new).subst (fun a => emb (ts a)) =
      wrappedWindowRow Q cv (binders.subst ts) (old.subst ts) (new.subst ts) := by
  unfold wrappedWindowRow wrappedWindowMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [clauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem rowRename {α β : Type} (Q : Program 3) (cv : Program 1) (binders old new : OTerm α)
    (j : α → β) :
    (wrappedWindowRow Q cv binders old new).relabel j =
      wrappedWindowRow Q cv (binders.relabel j) (old.relabel j) (new.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (wrappedWindowRow Q cv binders old new).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

theorem atCodeRow {α : Type} (Q : Program 3) (cv : Program 1) (binders old new : OTerm α) :
    atCode (wrappedWindowMotive Q cv old new) binders = wrappedWindowRow Q cv binders old new := by
  rw [atCode,instantiate,bindEmbedding,wrappedWindowMotive,rowSubst]
  simp only [liftBind,varBind]

theorem atIndexRow {α : Type} (Q : Program 3) (cv : Program 1) (old new : OTerm α) (i : Fin 3) :
    atIndex (wrappedWindowMotive Q cv old new) i =
      wrappedWindowRow Q cv (.var (.inr i)) (old.relabel Sum.inl) (new.relabel Sum.inl) := by
  rw [atIndex,wrappedWindowMotive,rowRename]
  simp only [Term.relabel_relabel,Term.relabel]
  rfl

private theorem matrixWitness {α : Type} (Q : Program 3) (cv : Program 1)
    (binders old new ctx ty q r : OTerm α) :
    (wrappedWindowMatrix Q cv binders old new).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![ctx,ty,q,r] : Fin 4 → OTerm α) i))) =
      wrappedWindowClause Q cv binders old new ctx ty q r := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![ctx,ty,q,r] : Fin 4 → OTerm α) i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (![ctx,ty,q,r] : Fin 4 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold wrappedWindowMatrix
  rw [he,clauseSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr]
  rfl

theorem rowUse {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Q : Program 3) (cv : Program 1) (binders old new ctx ty q r : OTerm α)
    (held : D B Γ (wrappedWindowRow Q cv binders old new)) :
    D B Γ (wrappedWindowClause Q cv binders old new ctx ty q r) := by
  have h := actualFiniteUniversalElimination B α 4 Γ (wrappedWindowMatrix Q cv binders old new)
    (fun i => emb ((![ctx,ty,q,r] : Fin 4 → OTerm α) i)) held
  rw [matrixWitness] at h
  exact h

theorem rowIntro {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Q : Program 3) (cv : Program 1) (binders old new : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx ty q r : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (wrappedWindowClause Q cv (binders.relabel j) (old.relabel j) (new.relabel j) ctx ty q r)) :
    D B Γ (wrappedWindowRow Q cv binders old new) := by
  unfold wrappedWindowRow
  apply actualFiniteUniversalIntroduction B α 4 Γ
  let j : α → α ⊕ Fin 4 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 4) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

#print axioms rowUse
#print axioms rowIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapWindowSyntaxProofV1
