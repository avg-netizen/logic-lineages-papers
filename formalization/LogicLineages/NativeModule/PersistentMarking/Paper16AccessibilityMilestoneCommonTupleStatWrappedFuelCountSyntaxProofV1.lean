module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof

/-! Frozen target7e25bdfea68e3ead244881d4c79a75d1fb7788f47e2346cf28e529f7ee0abed7.
The initial count, common head, and both outputs are quantified inside the object extra-count row. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCountSyntaxProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindTerm bindEmbedding nextEmbedding nextTerm suc sucSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst add addSubst)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
attribute [local irreducible] programGraph

private theorem inputs2Subst {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

def extendClause {α : Type} (count h H out bound : OTerm α) : Formula α :=
  (programGraph wrappedFuelLoop out ![h,H] ⊓
    programGraph wrappedFuelLoop bound ![add h count,H]).imp (ltF out (suc bound))
def extendMatrix {α : Type} (count : OTerm α) : Formula (α ⊕ Fin 4) :=
  extendClause (count.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))
    (.var (.inr 2)) (.var (.inr 3))
def extendRow {α : Type} (count : OTerm α) : Formula α := allBlock (extendMatrix count)

theorem extendClauseSubst {α β : Type} (count h H out bound : OTerm α) (ts : α → OTerm β) :
    (extendClause count h H out bound).subst (fun a => emb (ts a)) =
      extendClause (count.subst ts) (h.subst ts) (H.subst ts) (out.subst ts) (bound.subst ts) := by
  simp only [extendClause,impSubst,conjunctionSubst,programSubst,inputs2Subst,orderSubst,sucSubst,addSubst]

theorem extendRowSubst {α β : Type} (count : OTerm α) (ts : α → OTerm β) :
    (extendRow count).subst (fun a => emb (ts a)) = extendRow (count.subst ts) := by
  unfold extendRow extendMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [extendClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem extendRowRename {α β : Type} (count : OTerm α) (j : α → β) :
    (extendRow count).relabel j = extendRow (count.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (extendRow count).subst (fun a => emb (.var (j a))) = _
  rw [extendRowSubst]
  simp only [← termRelabelAsSubst]

theorem extendMatrixWitness {α : Type} (count h H out bound : OTerm α) :
    (extendMatrix count).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![h,H,out,bound] : Fin 4 → OTerm α) i))) =
      extendClause count h H out bound := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![h,H,out,bound] : Fin 4 → OTerm α) i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (![h,H,out,bound] : Fin 4 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold extendMatrix
  rw [he,extendClauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
  rfl

theorem extendRowInstantiate {α : Type} (count : OTerm (α ⊕ Fin 1)) (t : OTerm α) :
    instantiate (extendRow count) (emb t) = extendRow (count.subst (bindTerm t)) := by
  rw [instantiate,bindEmbedding,extendRowSubst]
theorem extendRowSuccessor {α : Type} (count : OTerm (α ⊕ Fin 1)) :
    successorInstance (extendRow count) = extendRow (count.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,extendRowSubst]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
theorem extendRowUse (count h H out bound : OTerm α) (held : D B Γ (extendRow count)) :
    D B Γ (extendClause count h H out bound) := by
  have got := actualFiniteUniversalElimination B α 4 Γ (extendMatrix count)
    (fun i => emb ((![h,H,out,bound] : Fin 4 → OTerm α) i)) held
  rw [extendMatrixWitness] at got
  exact got

theorem extendRowIntro (count : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (h H out bound : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (extendClause (count.relabel j) h H out bound)) :
    D B Γ (extendRow count) := by
  unfold extendRow
  apply actualFiniteUniversalIntroduction B α 4 Γ
  let j : α → α ⊕ Fin 4 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 4) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)
#print axioms extendRowUse
#print axioms extendRowIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCountSyntaxProofV1
