module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalContextInsertionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Binder and substitution laws for the frozen d170eb0d bounded path formula. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (add addSubst impSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF addRelabel orderRename)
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
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp impI mp wk)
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

@[reducible] def boundedRow {α : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra a b top h : OTerm α) : Formula α :=
  (stampLeast observer c t f u bs es (add low (suc extra)) a).imp
    ((ltF (add low (suc extra)) (suc top)).imp (boundedPositive raw L c t a b (suc extra) h))

@[reducible] def boundedAllRow {α : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra b top h : OTerm α) : Formula (α ⊕ Fin 1) :=
  let j : α → α ⊕ Fin 1 := Sum.inl
  boundedRow observer raw L (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j)
    (bs.relabel j) (es.relabel j) (low.relabel j) (extra.relabel j) (.var (.inr 0)) (b.relabel j) (top.relabel j) (h.relabel j)

@[reducible] def boundedAt {α : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra b top h : OTerm α) : Formula α :=
  allBlock (boundedAllRow observer raw L c t f u bs es low extra b top h)

@[reducible] def motive {α : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low b top h : OTerm α) : Formula (α ⊕ Fin 1) :=
  let j : α → α ⊕ Fin 1 := Sum.inl
  boundedAt observer raw L (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j)
    (bs.relabel j) (es.relabel j) (low.relabel j) (.var (.inr 0)) (b.relabel j) (top.relabel j) (h.relabel j)

private theorem rowSubst {β : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra a b top h : OTerm α) (ts : α → OTerm β) :
    (boundedRow observer raw L c t f u bs es low extra a b top h).subst (fun x => emb (ts x)) =
      boundedRow observer raw L (c.subst ts) (t.subst ts) (f.subst ts) (u.subst ts)
        (bs.subst ts) (es.subst ts) (low.subst ts) (extra.subst ts) (a.subst ts) (b.subst ts) (top.subst ts) (h.subst ts) := by
  simp only [boundedRow,impSubst,stampSubst,boundedSubst,orderSubst,addSubst,sucSubst]

private theorem atSubst {β : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra b top h : OTerm α) (ts : α → OTerm β) :
    (boundedAt observer raw L c t f u bs es low extra b top h).subst (fun x => emb (ts x)) =
      boundedAt observer raw L (c.subst ts) (t.subst ts) (f.subst ts) (u.subst ts)
        (bs.subst ts) (es.subst ts) (low.subst ts) (extra.subst ts) (b.subst ts) (top.subst ts) (h.subst ts) := by
  unfold boundedAt
  rw [allBlockSubst,liftedEmbedding]
  simp only [boundedAllRow,rowSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem atRename {β : Type} (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra b top h : OTerm α) (j : α → β) :
    (boundedAt observer raw L c t f u bs es low extra b top h).relabel j =
      boundedAt observer raw L (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j)
        (bs.relabel j) (es.relabel j) (low.relabel j) (extra.relabel j) (b.relabel j) (top.relabel j) (h.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (boundedAt observer raw L c t f u bs es low extra b top h).subst (fun x => emb (.var (j x))) = _
  simp only [atSubst,← termRelabelAsSubst]

theorem motiveAt (observer : Program 3) (raw : Program 5) (L : Program 3) (c t f u bs es low b top h extra : OTerm α) :
    instantiate (motive observer raw L c t f u bs es low b top h) (emb extra) =
      boundedAt observer raw L c t f u bs es low extra b top h := by
  rw [instantiate,bindEmbedding,motive,atSubst]
  simp only [liftBind,varBind]

theorem motiveNext (observer : Program 3) (raw : Program 5) (L : Program 3) (c t f u bs es low b top h : OTerm α) :
    successorInstance (motive observer raw L c t f u bs es low b top h) =
      boundedAt observer raw L (c.relabel Sum.inl) (t.relabel Sum.inl) (f.relabel Sum.inl) (u.relabel Sum.inl)
        (bs.relabel Sum.inl) (es.relabel Sum.inl) (low.relabel Sum.inl) (suc (.var (.inr 0)))
        (b.relabel Sum.inl) (top.relabel Sum.inl) (h.relabel Sum.inl) := by
  rw [successorInstance,nextEmbedding,motive,atSubst]
  simp only [nextTerm,nextLift,Term.subst,Sum.elim_inr]

theorem atUse (observer : Program 3) (raw : Program 5) (L : Program 3) (c t f u bs es low extra a b top h : OTerm α)
    (law : D B Γ (boundedAt observer raw L c t f u bs es low extra b top h))
    (input : D B Γ (stampLeast observer c t f u bs es (add low (suc extra)) a))
    (within : D B Γ (ltF (add low (suc extra)) (suc top))) :
    D B Γ (boundedPositive raw L c t a b (suc extra) h) := by
  obtain ⟨d⟩ := elimination B α 1 Γ (boundedAllRow observer raw L c t f u bs es low extra b top h)
    (fun _ => emb a) law
  rw [bindEmbedding] at d
  have view : D B Γ (boundedRow observer raw L c t f u bs es low extra a b top h) := by
    simpa only [boundedAllRow,rowSubst,liftBind,varBind] using (show D B Γ _ from ⟨d⟩)
  exact mp (mp view input) within

theorem atIntro (observer : Program 3) (raw : Program 5) (L : Program 3)
    (c t f u bs es low extra b top h : OTerm α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (stampLeast observer (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j) (bs.relabel j)
        (es.relabel j) (add (low.relabel j) (suc (extra.relabel j))) a) →
      D B Δ (ltF (add (low.relabel j) (suc (extra.relabel j))) (suc (top.relabel j))) →
      D B Δ (boundedPositive raw L (c.relabel j) (t.relabel j) a (b.relabel j) (suc (extra.relabel j)) (h.relabel j))) :
    D B Γ (boundedAt observer raw L c t f u bs es low extra b top h) := by
  apply introduction B α 1 Γ (boundedAllRow observer raw L c t f u bs es low extra b top h)
  let j : α → α ⊕ Fin 1 := Sum.inl
  let a : OTerm (α ⊕ Fin 1) := .var (.inr 0)
  let stamp := add (low.relabel j) (suc (extra.relabel j))
  let P := stampLeast observer (c.relabel j) (t.relabel j) (f.relabel j) (u.relabel j) (bs.relabel j)
    (es.relabel j) stamp a
  let Q := ltF stamp (suc (top.relabel j))
  let G := Γ.map (fun f => f.relabel j)
  let Δ := Q :: P :: G
  change D B G (P.imp (Q.imp
    (boundedPositive raw L (c.relabel j) (t.relabel j) a (b.relabel j) (suc (extra.relabel j)) (h.relabel j))))
  apply impI
  apply impI
  exact use (α ⊕ Fin 1) j Δ a
    (fun p hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p,hp,rfl⟩))) (wk hyp) hyp

#print axioms atIntro
#print axioms atUse

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedSyntaxProofV2
