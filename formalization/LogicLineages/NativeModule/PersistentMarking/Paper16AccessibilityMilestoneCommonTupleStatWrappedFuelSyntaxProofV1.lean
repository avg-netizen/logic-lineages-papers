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
The head and both actual outputs are quantified inside the object count row. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelSyntaxProofV1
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
open ID1Completion.InternalAdditionLawsProof (impSubst)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
attribute [local irreducible] programGraph

private theorem inputs2Subst {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

def repeatClause {α : Type} (count h H out bound : OTerm α) : Formula α :=
  (ltF h (suc H) ⊓ (programGraph wrappedFuelLoop out ![count,h] ⊓
    programGraph wrappedFuelLoop bound ![count,H])).imp (ltF out (suc bound))
def repeatMatrix {α : Type} (count : OTerm α) : Formula (α ⊕ Fin 4) :=
  repeatClause (count.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))
    (.var (.inr 2)) (.var (.inr 3))
def repeatRow {α : Type} (count : OTerm α) : Formula α := allBlock (repeatMatrix count)

theorem repeatClauseSubst {α β : Type} (count h H out bound : OTerm α) (ts : α → OTerm β) :
    (repeatClause count h H out bound).subst (fun a => emb (ts a)) =
      repeatClause (count.subst ts) (h.subst ts) (H.subst ts) (out.subst ts) (bound.subst ts) := by
  simp only [repeatClause,impSubst,conjunctionSubst,programSubst,inputs2Subst,orderSubst,sucSubst]

theorem repeatRowSubst {α β : Type} (count : OTerm α) (ts : α → OTerm β) :
    (repeatRow count).subst (fun a => emb (ts a)) = repeatRow (count.subst ts) := by
  unfold repeatRow repeatMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [repeatClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem repeatRowRename {α β : Type} (count : OTerm α) (j : α → β) :
    (repeatRow count).relabel j = repeatRow (count.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (repeatRow count).subst (fun a => emb (.var (j a))) = _
  rw [repeatRowSubst]
  simp only [← termRelabelAsSubst]

theorem repeatMatrixWitness {α : Type} (count h H out bound : OTerm α) :
    (repeatMatrix count).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![h,H,out,bound] : Fin 4 → OTerm α) i))) =
      repeatClause count h H out bound := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![h,H,out,bound] : Fin 4 → OTerm α) i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (![h,H,out,bound] : Fin 4 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold repeatMatrix
  rw [he,repeatClauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
  rfl

theorem repeatRowInstantiate {α : Type} (count : OTerm (α ⊕ Fin 1)) (t : OTerm α) :
    instantiate (repeatRow count) (emb t) = repeatRow (count.subst (bindTerm t)) := by
  rw [instantiate,bindEmbedding,repeatRowSubst]
theorem repeatRowSuccessor {α : Type} (count : OTerm (α ⊕ Fin 1)) :
    successorInstance (repeatRow count) = repeatRow (count.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,repeatRowSubst]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
theorem repeatRowUse (count h H out bound : OTerm α) (held : D B Γ (repeatRow count)) :
    D B Γ (repeatClause count h H out bound) := by
  have got := actualFiniteUniversalElimination B α 4 Γ (repeatMatrix count)
    (fun i => emb ((![h,H,out,bound] : Fin 4 → OTerm α) i)) held
  rw [repeatMatrixWitness] at got
  exact got

theorem repeatRowIntro (count : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (h H out bound : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (repeatClause (count.relabel j) h H out bound)) :
    D B Γ (repeatRow count) := by
  unfold repeatRow
  apply actualFiniteUniversalIntroduction B α 4 Γ
  let j : α → α ⊕ Fin 4 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 4) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)
#print axioms repeatRowUse
#print axioms repeatRowIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelSyntaxProofV1
