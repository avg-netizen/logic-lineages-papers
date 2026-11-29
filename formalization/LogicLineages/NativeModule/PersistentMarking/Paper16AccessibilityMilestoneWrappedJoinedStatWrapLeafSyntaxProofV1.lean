module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapLeafTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksProof

/-! Frozen target SHA-256 7923cb2f43cb09790f73b82e80a9dee0235cc85085b782bd7210c1f00c4d682e. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapLeafSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
  (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalGraphCompositionSyntaxProof (exsSubst bindSubst)
open ID1Completion.InternalFiniteBlocksProof (actualFiniteExistentialIntroduction actualFiniteExistentialElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind zSubst sucSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScalarEdge (windowTape)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrapLeafTargetsV1

attribute [local irreducible] programGraph

private theorem vectorSubst1 {α β : Type} (a : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![a] : Fin 1 → OTerm α) i).subst ts) = ![a.subst ts] := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem vectorSubst3 {α β : Type} (a b c : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![a,b,c] : Fin 3 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts,c.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem dataSubst {α β : Type} (Q : Program 3) (cv : Program 1)
    (a b ctx ty : OTerm α) (ts : α → OTerm β) :
    (leafWindowsData Q cv a b ctx ty).subst (fun t => emb (ts t)) =
      leafWindowsData Q cv (a.subst ts) (b.subst ts) (ctx.subst ts) (ty.subst ts) := by
  simp only [leafWindowsData,conjunctionSubst,unary,windowAt,windowTape,programSubst,
    vectorSubst1,vectorSubst3,sucSubst,zSubst]

private theorem blockSubst {α β : Type} {k : Nat} (phi : Formula (α ⊕ Fin k))
    (ts : α → ID1Completion.InternalCalculus.Term β) :
    (block phi).subst ts = block (phi.subst
      (Sum.elim (fun a => (ts a).relabel Sum.inl) (fun i => .var (.inr i)))) := by
  unfold block
  rw [exsSubst,bindSubst]

private theorem leafSubst {α β : Type} (Q : Program 3) (cv : Program 1)
    (a b : OTerm α) (ts : α → OTerm β) :
    (hasLeafWindows Q cv a b).subst (fun t => emb (ts t)) = hasLeafWindows Q cv (a.subst ts) (b.subst ts) := by
  unfold hasLeafWindows leafWindowsMatrix
  rw [blockSubst,liftedEmbedding]
  simp only [dataSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem leafRename {α β : Type} (Q : Program 3) (cv : Program 1) (a b : OTerm α) (j : α → β) :
    (hasLeafWindows Q cv a b).relabel j = hasLeafWindows Q cv (a.relabel j) (b.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (hasLeafWindows Q cv a b).subst (fun t => emb (.var (j t))) = _
  rw [leafSubst]
  simp only [← termRelabelAsSubst]

private theorem clauseSubst {α β : Type} (Q : Program 3) (cv : Program 1)
    (binders old new ctx ty q r : OTerm α) (ts : α → OTerm β) :
    (wrappedLeafClause Q cv binders old new ctx ty q r).subst (fun a => emb (ts a)) =
      wrappedLeafClause Q cv (binders.subst ts) (old.subst ts) (new.subst ts)
        (ctx.subst ts) (ty.subst ts) (q.subst ts) (r.subst ts) := by
  simp only [wrappedLeafClause,impSubst,unary,statLambdaWrapGraph,recGraph,windowAt,windowTape,
    programSubst,consTermSubst,emptySubst,vectorSubst1,vectorSubst3,sucSubst,zSubst,leafSubst]

private theorem rowSubst {α β : Type} (Q : Program 3) (cv : Program 1)
    (binders old new : OTerm α) (ts : α → OTerm β) :
    (wrappedLeafRow Q cv binders old new).subst (fun a => emb (ts a)) =
      wrappedLeafRow Q cv (binders.subst ts) (old.subst ts) (new.subst ts) := by
  unfold wrappedLeafRow wrappedLeafMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [clauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem rowRename {α β : Type} (Q : Program 3) (cv : Program 1) (binders old new : OTerm α)
    (j : α → β) :
    (wrappedLeafRow Q cv binders old new).relabel j =
      wrappedLeafRow Q cv (binders.relabel j) (old.relabel j) (new.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (wrappedLeafRow Q cv binders old new).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

theorem atCodeRow {α : Type} (Q : Program 3) (cv : Program 1) (binders old new : OTerm α) :
    atCode (wrappedLeafMotive Q cv old new) binders = wrappedLeafRow Q cv binders old new := by
  rw [atCode,instantiate,bindEmbedding,wrappedLeafMotive,rowSubst]
  simp only [liftBind,varBind]

theorem atIndexRow {α : Type} (Q : Program 3) (cv : Program 1) (old new : OTerm α) (i : Fin 3) :
    atIndex (wrappedLeafMotive Q cv old new) i =
      wrappedLeafRow Q cv (.var (.inr i)) (old.relabel Sum.inl) (new.relabel Sum.inl) := by
  rw [atIndex,wrappedLeafMotive,rowRename]
  simp only [Term.relabel_relabel,Term.relabel]
  rfl

private theorem matrixWitness {α : Type} (Q : Program 3) (cv : Program 1)
    (binders old new ctx ty q r : OTerm α) :
    (wrappedLeafMatrix Q cv binders old new).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![ctx,ty,q,r] : Fin 4 → OTerm α) i))) =
      wrappedLeafClause Q cv binders old new ctx ty q r := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![ctx,ty,q,r] : Fin 4 → OTerm α) i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (![ctx,ty,q,r] : Fin 4 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold wrappedLeafMatrix
  rw [he,clauseSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr]
  rfl

theorem rowUse {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Q : Program 3) (cv : Program 1) (binders old new ctx ty q r : OTerm α)
    (held : D B Γ (wrappedLeafRow Q cv binders old new)) :
    D B Γ (wrappedLeafClause Q cv binders old new ctx ty q r) := by
  have h := actualFiniteUniversalElimination B α 4 Γ (wrappedLeafMatrix Q cv binders old new)
    (fun i => emb ((![ctx,ty,q,r] : Fin 4 → OTerm α) i)) held
  rw [matrixWitness] at h
  exact h

theorem rowIntro {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Q : Program 3) (cv : Program 1) (binders old new : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx ty q r : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (wrappedLeafClause Q cv (binders.relabel j) (old.relabel j) (new.relabel j) ctx ty q r)) :
    D B Γ (wrappedLeafRow Q cv binders old new) := by
  unfold wrappedLeafRow
  apply actualFiniteUniversalIntroduction B α 4 Γ
  let j : α → α ⊕ Fin 4 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 4) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

private theorem leafWitness {α : Type} (Q : Program 3) (cv : Program 1) (a b c t : OTerm α) :
    (leafWindowsMatrix Q cv a b).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![c,t] : Fin 2 → OTerm α) i))) =
      leafWindowsData Q cv a b c t := by
  have h : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![c,t] : Fin 2 → OTerm α) i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var (![c,t] : Fin 2 → OTerm α) x)) := by
    funext x
    cases x <;> rfl
  unfold leafWindowsMatrix
  rw [h,dataSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr]
  rfl

theorem provideLeaf {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Q : Program 3) (cv : Program 1) (a b c t : OTerm α) (held : D B Γ (leafWindowsData Q cv a b c t)) :
    D B Γ (hasLeafWindows Q cv a b) := by
  unfold hasLeafWindows
  apply actualFiniteExistentialIntroduction B α 2 Γ (leafWindowsMatrix Q cv a b)
    (fun i => emb ((![c,t] : Fin 2 → OTerm α) i))
  rw [leafWitness]
  exact held

theorem leafCases {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Q : Program 3) (cv : Program 1) (a b : OTerm α) (goal : Formula α)
    (held : D B Γ (hasLeafWindows Q cv a b))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (c t : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (leafWindowsData Q cv (a.relabel j) (b.relabel j) c t) → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  let j : α → α ⊕ Fin 2 := Sum.inl
  let row := leafWindowsMatrix Q cv a b
  let Δ := row :: Γ.map (fun f => f.relabel j)
  apply actualFiniteExistentialElimination B α 2 Γ row goal held
  exact use (α ⊕ Fin 2) j Δ (.var (.inr 0)) (.var (.inr 1))
    (fun f mem => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,mem,rfl⟩))
    ⟨Derivation.hypothesis List.mem_cons_self⟩

#print axioms rowUse
#print axioms rowIntro
#print axioms provideLeaf
#print axioms leafCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapLeafSyntaxProofV1
