module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalContextInsertionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Binder and substitution laws for the frozen 9827cead bounded path formula. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (add addSubst impSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalFiniteBlocksProof (actualFiniteExistentialIntroduction actualFiniteExistentialElimination)
open ID1Completion.SourceComputabilityCompletion.OriginalContextInsertionSyntaxProof (blockSubst)
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (existsSubst)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst conjunctionSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb suc sucSubst zSubst liftBind varBind bindEmbedding nextEmbedding nextTerm nextLift)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (numeralSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (rawConsSubst packedBodySubst)
open NumberedWindowInternalSparsePositiveHeadDecompositionTargets (positiveAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp impI mp)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2 (stampLeast)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem vector2 {β : Type} (u v : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![u,v] : Fin 2 → OTerm α) i).subst ts) = ![u.subst ts,v.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem vector3 {β : Type} (u v w : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![u,v,w] : Fin 3 → OTerm α) i).subst ts) = ![u.subst ts,v.subst ts,w.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i

private theorem vector5 {β : Type} (u v w x y : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 5 => ((![u,v,w,x,y] : Fin 5 → OTerm α) i).subst ts) =
      ![u.subst ts,v.subst ts,w.subst ts,x.subst ts,y.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))))) i

private theorem stampSubst {β : Type} (observer : Program 3) (c t f u bs es hi a : OTerm α) (ts : α → OTerm β) :
    (stampLeast observer c t f u bs es hi a).subst (fun x => emb (ts x)) =
      stampLeast observer (c.subst ts) (t.subst ts) (f.subst ts) (u.subst ts)
        (bs.subst ts) (es.subst ts) (hi.subst ts) (a.subst ts) := by
  simp only [stampLeast,programSubst,vector3,sucSubst,labelOutput,rawConsSubst,
    packedBodySubst,numeralSubst,List.map_cons,List.map_nil]

private theorem boundedDataSubst {β : Type} (raw : Program 5) (L : Program 3)
    (c t a b n h cert bound : OTerm α) (ts : α → OTerm β) :
    (boundedPositiveData raw L c t a b n h cert bound).subst (fun x => emb (ts x)) =
      boundedPositiveData raw L (c.subst ts) (t.subst ts) (a.subst ts) (b.subst ts)
        (n.subst ts) (h.subst ts) (cert.subst ts) (bound.subst ts) := by
  simp only [boundedPositiveData,positiveAt,conjunctionSubst,programSubst,vector5,vector2,orderSubst,sucSubst,zSubst]

private theorem boundedSubst {β : Type} (raw : Program 5) (L : Program 3)
    (c t a b n h : OTerm α) (ts : α → OTerm β) :
    (boundedPositive raw L c t a b n h).subst (fun x => emb (ts x)) =
      boundedPositive raw L (c.subst ts) (t.subst ts) (a.subst ts) (b.subst ts) (n.subst ts) (h.subst ts) := by
  unfold boundedPositive boundedPositiveRow
  rw [blockSubst,liftedEmbedding]
  simp only [boundedDataSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem boundedRename {β : Type} (raw : Program 5) (L : Program 3)
    (c t a b n h : OTerm α) (j : α → β) :
    (boundedPositive raw L c t a b n h).relabel j =
      boundedPositive raw L (c.relabel j) (t.relabel j) (a.relabel j) (b.relabel j) (n.relabel j) (h.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (boundedPositive raw L c t a b n h).subst (fun x => emb (.var (j x))) = _
  simp only [boundedSubst,← termRelabelAsSubst]

theorem boundedIntro (raw : Program 5) (L : Program 3) (c t a b n h cert bound : OTerm α)
    (data : D B Γ (boundedPositiveData raw L c t a b n h cert bound)) :
    D B Γ (boundedPositive raw L c t a b n h) := by
  let xs : Fin 2 → OTerm α := ![cert,bound]
  apply actualFiniteExistentialIntroduction B α 2 Γ (boundedPositiveRow raw L c t a b n h)
    (fun i => emb (xs i))
  have tape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (xs i)) = (fun x => emb (Sum.elim FirstOrder.Language.Term.var xs x)) := by
    funext x
    cases x <;> rfl
  rw [tape]
  simpa only [boundedPositiveRow,boundedDataSubst,witnessLift,Term.subst,Sum.elim_inr,
    show xs 0 = cert from rfl, show xs 1 = bound from rfl] using data

theorem boundedCases (raw : Program 5) (L : Program 3) (c t a b n h : OTerm α) (goal : Formula α)
    (known : D B Γ (boundedPositive raw L c t a b n h))
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (cert bound : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (boundedPositiveData raw L (c.relabel j) (t.relabel j) (a.relabel j) (b.relabel j)
        (n.relabel j) (h.relabel j) cert bound) → D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply actualFiniteExistentialElimination B α 2 Γ (boundedPositiveRow raw L c t a b n h) goal known
  let row := boundedPositiveRow raw L c t a b n h
  let j : α → α ⊕ Fin 2 := Sum.inl
  let Δ := row :: Γ.map (fun f => f.relabel j)
  exact next (α ⊕ Fin 2) j Δ (.var (.inr 0)) (.var (.inr 1))
    (fun f hf => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩))
    ⟨Derivation.hypothesis List.mem_cons_self⟩

@[reducible] def boundedRow {α : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra a b h : OTerm α) : Formula α :=
  (stampLeast observer c t f u bs es (add low (suc extra)) a).imp
    (boundedPositive raw L c t a b (suc extra) h)

@[reducible] def boundedAllRow {α : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra b h : OTerm α) : Formula (α ⊕ Fin 1) :=
  let j : α → α ⊕ Fin 1 := Sum.inl
  boundedRow observer raw L (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j)
    (bs.relabel j) (es.relabel j) (low.relabel j) (extra.relabel j) (.var (.inr 0)) (b.relabel j) (h.relabel j)

@[reducible] def boundedAt {α : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra b h : OTerm α) : Formula α :=
  allBlock (boundedAllRow observer raw L c t f u bs es low extra b h)

@[reducible] def motive {α : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low b h : OTerm α) : Formula (α ⊕ Fin 1) :=
  let j : α → α ⊕ Fin 1 := Sum.inl
  boundedAt observer raw L (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j)
    (bs.relabel j) (es.relabel j) (low.relabel j) (.var (.inr 0)) (b.relabel j) (h.relabel j)

private theorem rowSubst {β : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra a b h : OTerm α) (ts : α → OTerm β) :
    (boundedRow observer raw L c t f u bs es low extra a b h).subst (fun x => emb (ts x)) =
      boundedRow observer raw L (c.subst ts) (t.subst ts) (f.subst ts) (u.subst ts)
        (bs.subst ts) (es.subst ts) (low.subst ts) (extra.subst ts) (a.subst ts) (b.subst ts) (h.subst ts) := by
  simp only [boundedRow,impSubst,stampSubst,boundedSubst,addSubst,sucSubst]

private theorem atSubst {β : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra b h : OTerm α) (ts : α → OTerm β) :
    (boundedAt observer raw L c t f u bs es low extra b h).subst (fun x => emb (ts x)) =
      boundedAt observer raw L (c.subst ts) (t.subst ts) (f.subst ts) (u.subst ts)
        (bs.subst ts) (es.subst ts) (low.subst ts) (extra.subst ts) (b.subst ts) (h.subst ts) := by
  unfold boundedAt
  rw [allBlockSubst,liftedEmbedding]
  simp only [boundedAllRow,rowSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem atRename {β : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra b h : OTerm α) (j : α → β) :
    (boundedAt observer raw L c t f u bs es low extra b h).relabel j =
      boundedAt observer raw L (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j)
        (bs.relabel j) (es.relabel j) (low.relabel j) (extra.relabel j) (b.relabel j) (h.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (boundedAt observer raw L c t f u bs es low extra b h).subst (fun x => emb (.var (j x))) = _
  simp only [atSubst,← termRelabelAsSubst]

theorem motiveAt (observer : Program 3) (raw : Program 5) (L : Program 3) (c t f u bs es low b h extra : OTerm α) :
    instantiate (motive observer raw L c t f u bs es low b h) (emb extra) =
      boundedAt observer raw L c t f u bs es low extra b h := by
  rw [instantiate,bindEmbedding,motive,atSubst]
  simp only [liftBind,varBind]

theorem motiveNext (observer : Program 3) (raw : Program 5) (L : Program 3) (c t f u bs es low b h : OTerm α) :
    successorInstance (motive observer raw L c t f u bs es low b h) =
      boundedAt observer raw L (c.relabel Sum.inl) (t.relabel Sum.inl) (f.relabel Sum.inl) (u.relabel Sum.inl)
        (bs.relabel Sum.inl) (es.relabel Sum.inl) (low.relabel Sum.inl) (suc (.var (.inr 0)))
        (b.relabel Sum.inl) (h.relabel Sum.inl) := by
  rw [successorInstance,nextEmbedding,motive,atSubst]
  simp only [nextTerm,nextLift,Term.subst,Sum.elim_inr]

theorem atUse (observer : Program 3) (raw : Program 5) (L : Program 3) (c t f u bs es low extra a b h : OTerm α)
    (law : D B Γ (boundedAt observer raw L c t f u bs es low extra b h))
    (input : D B Γ (stampLeast observer c t f u bs es (add low (suc extra)) a)) :
    D B Γ (boundedPositive raw L c t a b (suc extra) h) := by
  obtain ⟨d⟩ := elimination B α 1 Γ (boundedAllRow observer raw L c t f u bs es low extra b h)
    (fun _ => emb a) law
  rw [bindEmbedding] at d
  have view : D B Γ (boundedRow observer raw L c t f u bs es low extra a b h) := by
    simpa only [boundedAllRow,rowSubst,liftBind,varBind] using (show D B Γ _ from ⟨d⟩)
  exact mp view input

theorem atIntro (observer : Program 3) (raw : Program 5) (L : Program 3) (c t f u bs es low extra b h : OTerm α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (stampLeast observer (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j) (bs.relabel j)
        (es.relabel j) ((add low (suc extra)).relabel j) a) →
      D B Δ (boundedPositive raw L (c.relabel j) (t.relabel j) a (b.relabel j) ((suc extra).relabel j) (h.relabel j))) :
    D B Γ (boundedAt observer raw L c t f u bs es low extra b h) := by
  apply introduction B α 1 Γ (boundedAllRow observer raw L c t f u bs es low extra b h)
  let j : α → α ⊕ Fin 1 := Sum.inl
  let a : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let P := stampLeast observer (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j) (bs.relabel j)
    (es.relabel j) (add (low.relabel j) (suc (extra.relabel j))) a
  let Δ := P :: Γ.map weaken
  have out := use (α ⊕ Fin 1) j Δ a (fun p hp => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
    (by simpa only [addRelabel,ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel] using
      (show D B Δ P from hyp))
  change D B (Γ.map (fun f => f.relabel j)) (P.imp
    (boundedPositive raw L (c.relabel j) (t.relabel j) a (b.relabel j) (suc (extra.relabel j)) (h.relabel j)))
  apply impI
  change D B Δ
    (boundedPositive raw L (c.relabel j) (t.relabel j) a (b.relabel j) (suc (extra.relabel j)) (h.relabel j))
  rw [ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel] at out
  exact out

#print axioms boundedIntro
#print axioms boundedCases
#print axioms atIntro
#print axioms atUse

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV1
