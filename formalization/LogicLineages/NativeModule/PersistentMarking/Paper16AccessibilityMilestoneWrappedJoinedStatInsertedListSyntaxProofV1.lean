module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalContextInsertionSyntaxProof

/-! Frozen 2a871afb. The original input member relation and exact
address map remain in the object induction motive. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalFiniteBlocksProof (actualFiniteExistentialIntroduction actualFiniteExistentialElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst conjunctionSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind sucSubst zSubst)
open ID1Completion.SourceComputabilityCompletion.OriginalContextInsertionSyntaxProof (blockSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalDirectInsertedRowTargets (oneTerm)
open NumberedWindowInternalDirectInsertedScanTargets (loopAccept)
open NumberedWindowInternalFunctionalRawRepackProof (repackGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem vector1 {β : Type} (u : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![u] : Fin 1 → OTerm α) i).subst ts) = ![u.subst ts] := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem vector2 {β : Type} (u v : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![u,v] : Fin 2 → OTerm α) i).subst ts) = ![u.subst ts,v.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem dataSubst {β : Type} (path : Program 3) (a m r H rows raw count bound : OTerm α) (ts : α → OTerm β) :
    (StatInsertListData path a m r H rows raw count bound).subst (fun x => emb (ts x)) =
      StatInsertListData path (a.subst ts) (m.subst ts) (r.subst ts) (H.subst ts) (rows.subst ts)
        (raw.subst ts) (count.subst ts) (bound.subst ts) := by
  simp only [StatInsertListData,repackGraph,loopAccept,recGraph,unary,oneTerm,NumberedWindowInternalDirectInsertedRowTargets.Zero,
    conjunctionSubst,programSubst,consTermSubst,emptySubst,vector1,vector2,orderSubst,sucSubst,zSubst]

private theorem insertSubst {β : Type} (path : Program 3) (a m r H : OTerm α) (ts : α → OTerm β) :
    (StatInsertList path a m r H).subst (fun x => emb (ts x)) =
      StatInsertList path (a.subst ts) (m.subst ts) (r.subst ts) (H.subst ts) := by
  unfold StatInsertList StatInsertListRow
  rw [blockSubst,liftedEmbedding]
  simp only [dataSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem insertRename {β : Type} (path : Program 3) (a m r H : OTerm α) (j : α → β) :
    (StatInsertList path a m r H).relabel j =
      StatInsertList path (a.relabel j) (m.relabel j) (r.relabel j) (H.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (StatInsertList path a m r H).subst (fun x => emb (.var (j x))) = _
  simp only [insertSubst,← termRelabelAsSubst]

theorem insertIntro (path : Program 3) (a m r H rows raw count bound : OTerm α)
    (seen : D B Γ (StatInsertListData path a m r H rows raw count bound)) :
    D B Γ (StatInsertList path a m r H) := by
  let xs : Fin 4 → OTerm α := ![rows,raw,count,bound]
  apply actualFiniteExistentialIntroduction B α 4 Γ (StatInsertListRow path a m r H) (fun i => emb (xs i))
  have tape : Sum.elim FirstOrder.Language.Term.var (fun i => emb (xs i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var xs x)) := by
    funext x
    cases x <;> rfl
  rw [tape]
  simpa only [StatInsertListRow,dataSubst,witnessLift,Term.subst,Sum.elim_inr,
    show xs 0 = rows from rfl, show xs 1 = raw from rfl, show xs 2 = count from rfl,
    show xs 3 = bound from rfl] using seen

theorem insertCases (path : Program 3) (a m r H : OTerm α) (goal : Formula α)
    (seen : D B Γ (StatInsertList path a m r H))
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (rows raw count bound : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (StatInsertListData path (a.relabel j) (m.relabel j) (r.relabel j) (H.relabel j) rows raw count bound) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply actualFiniteExistentialElimination B α 4 Γ (StatInsertListRow path a m r H) goal seen
  let j : α → α ⊕ Fin 4 := Sum.inl
  let G := StatInsertListRow path a m r H :: Γ.map (fun f => f.relabel j)
  exact next (α ⊕ Fin 4) j G (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))
    (fun f hf => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨f,hf,rfl⟩)) ⟨Derivation.hypothesis List.mem_cons_self⟩

def subsetClause {α : Type} (xs ys elt : OTerm α) : Formula α :=
  (memberGraph xs elt).imp (memberGraph ys elt)

def subsetMatrix {α : Type} (xs ys : OTerm α) : Formula (α ⊕ Fin 1) :=
  subsetClause (xs.relabel Sum.inl) (ys.relabel Sum.inl) (.var (.inr 0))

def subsetAt {α : Type} (xs ys : OTerm α) : Formula α := allBlock (subsetMatrix xs ys)

private theorem subsetClauseSubst {β : Type} (xs ys elt : OTerm α) (ts : α → OTerm β) :
    (subsetClause xs ys elt).subst (fun x => emb (ts x)) =
      subsetClause (xs.subst ts) (ys.subst ts) (elt.subst ts) := by
  simp only [subsetClause,impSubst,memberGraph,programSubst,vector2,sucSubst,zSubst]

private theorem subsetSubst {β : Type} (xs ys : OTerm α) (ts : α → OTerm β) :
    (subsetAt xs ys).subst (fun x => emb (ts x)) = subsetAt (xs.subst ts) (ys.subst ts) := by
  unfold subsetAt subsetMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [subsetClauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem subsetRename {β : Type} (xs ys : OTerm α) (j : α → β) :
    (subsetAt xs ys).relabel j = subsetAt (xs.relabel j) (ys.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (subsetAt xs ys).subst (fun x => emb (.var (j x))) = _
  simp only [subsetSubst,← termRelabelAsSubst]

private theorem unaryTape (v : OTerm α) :
    Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => emb v) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => v) x)) := by
  funext a
  cases a <;> rfl

theorem subsetUse (xs ys elt : OTerm α) (known : D B Γ (subsetAt xs ys)) :
    D B Γ (subsetClause xs ys elt) := by
  have got := actualFiniteUniversalElimination B α 1 Γ (subsetMatrix xs ys) (fun _ => emb elt) known
  rw [unaryTape,subsetMatrix,subsetClauseSubst] at got
  simpa only [witnessLift,Term.subst,Sum.elim_inr] using got

theorem subsetIntro (xs ys : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (elt : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) → D B Δ (subsetClause (xs.relabel j) (ys.relabel j) elt)) :
    D B Γ (subsetAt xs ys) := by
  apply actualFiniteUniversalIntroduction B α 1 Γ (subsetMatrix xs ys)
  let j : α → α ⊕ Fin 1 := Sum.inl
  exact step (α ⊕ Fin 1) j (Γ.map (fun f => f.relabel j)) (.var (.inr 0))
    (fun f hf => List.mem_map.mpr ⟨f,hf,rfl⟩)

def listClause {α : Type} (L path : Program 3) (types : List Nat)
    (code ctx original removed H mapped : OTerm α) : Formula α :=
  (programGraph (addressSlots L types) mapped ![code,ctx]).imp
    ((subsetAt code original).imp (StatInsertList path code mapped removed H))

def listMatrix {α : Type} (L path : Program 3) (types : List Nat)
    (code ctx original removed H : OTerm α) : Formula (α ⊕ Fin 1) :=
  let j : α → α ⊕ Fin 1 := Sum.inl
  listClause L path types (code.relabel j) (ctx.relabel j) (original.relabel j) (removed.relabel j)
    (H.relabel j) (.var (.inr 0))

def listRow {α : Type} (L path : Program 3) (types : List Nat)
    (code ctx original removed H : OTerm α) : Formula α :=
  allBlock (listMatrix L path types code ctx original removed H)

def motive {α : Type} (L path : Program 3) (types : List Nat)
    (ctx original removed H : OTerm α) : Formula (α ⊕ Fin 1) :=
  let j : α → α ⊕ Fin 1 := Sum.inl
  listRow L path types (.var (.inr 0)) (ctx.relabel j) (original.relabel j) (removed.relabel j) (H.relabel j)

private theorem listClauseSubst {β : Type} (L path : Program 3) (types : List Nat)
    (code ctx original removed H out : OTerm α) (ts : α → OTerm β) :
    (listClause L path types code ctx original removed H out).subst (fun x => emb (ts x)) =
      listClause L path types (code.subst ts) (ctx.subst ts) (original.subst ts) (removed.subst ts)
        (H.subst ts) (out.subst ts) := by
  simp only [listClause,impSubst,programSubst,vector2,subsetSubst,insertSubst]

private theorem listSubst {β : Type} (L path : Program 3) (types : List Nat)
    (code ctx original removed H : OTerm α) (ts : α → OTerm β) :
    (listRow L path types code ctx original removed H).subst (fun x => emb (ts x)) =
      listRow L path types (code.subst ts) (ctx.subst ts) (original.subst ts) (removed.subst ts) (H.subst ts) := by
  unfold listRow listMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [listClauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem listRename {β : Type} (L path : Program 3) (types : List Nat)
    (code ctx original removed H : OTerm α) (j : α → β) :
    (listRow L path types code ctx original removed H).relabel j =
      listRow L path types (code.relabel j) (ctx.relabel j) (original.relabel j) (removed.relabel j) (H.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (listRow L path types code ctx original removed H).subst (fun x => emb (.var (j x))) = _
  simp only [listSubst,← termRelabelAsSubst]

theorem motiveCode (L path : Program 3) (types : List Nat) (ctx original removed H code : OTerm α) :
    atCode (motive L path types ctx original removed H) code = listRow L path types code ctx original removed H := by
  rw [atCode,instantiate,bindEmbedding,motive,listSubst]
  simp only [liftBind,varBind]

theorem motiveIndex (L path : Program 3) (types : List Nat) (ctx original removed H : OTerm α) (i : Fin 3) :
    atIndex (motive L path types ctx original removed H) i =
      listRow L path types (.var (.inr i)) (ctx.relabel Sum.inl) (original.relabel Sum.inl)
        (removed.relabel Sum.inl) (H.relabel Sum.inl) := by
  rw [atIndex,motive,listRename]
  simp only [Term.relabel_relabel,Term.relabel]
  rfl

theorem listUse (L path : Program 3) (types : List Nat) (code ctx original removed H out : OTerm α)
    (known : D B Γ (listRow L path types code ctx original removed H)) :
    D B Γ (listClause L path types code ctx original removed H out) := by
  have got := actualFiniteUniversalElimination B α 1 Γ (listMatrix L path types code ctx original removed H)
    (fun _ => emb out) known
  rw [unaryTape,listMatrix,listClauseSubst] at got
  simpa only [witnessLift,Term.subst,Sum.elim_inr] using got

theorem listIntro (L path : Program 3) (types : List Nat) (code ctx original removed H : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (listClause L path types (code.relabel j) (ctx.relabel j) (original.relabel j)
        (removed.relabel j) (H.relabel j) out)) :
    D B Γ (listRow L path types code ctx original removed H) := by
  apply actualFiniteUniversalIntroduction B α 1 Γ (listMatrix L path types code ctx original removed H)
  let j : α → α ⊕ Fin 1 := Sum.inl
  exact step (α ⊕ Fin 1) j (Γ.map (fun f => f.relabel j)) (.var (.inr 0))
    (fun f hf => List.mem_map.mpr ⟨f,hf,rfl⟩)

#print axioms insertIntro
#print axioms insertCases
#print axioms subsetIntro
#print axioms subsetUse
#print axioms listIntro
#print axioms listUse

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListSyntaxProofV1
