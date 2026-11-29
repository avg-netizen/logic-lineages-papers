module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof

/-! Frozen target 342341beb6a7928c5b651ec87548148ee35ef029718676f4fd993bc3064de860.
The common cap and actual outputs are quantified inside the induction row.  -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelSyntaxProofV1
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
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
attribute [local irreducible] programGraph

private theorem inputs2Subst {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

def repackFuelClause {α : Type} (count cap out bound : OTerm α) : Formula α :=
  (programGraph statRepeat out ![count,cap] ⊓
    programGraph wrappedFuelLoop bound ![count,cap]).imp (ltF out (suc bound))
def repackFuelMatrix {α : Type} (count : OTerm α) : Formula (α ⊕ Fin 3) :=
  repackFuelClause (count.relabel Sum.inl) (.var (.inr 0))
    (.var (.inr 1)) (.var (.inr 2))
def repackFuelRow {α : Type} (count : OTerm α) : Formula α := allBlock (repackFuelMatrix count)

theorem repackFuelClauseSubst {α β : Type} (count cap out bound : OTerm α) (ts : α → OTerm β) :
    (repackFuelClause count cap out bound).subst (fun a => emb (ts a)) =
      repackFuelClause (count.subst ts) (cap.subst ts) (out.subst ts) (bound.subst ts) := by
  simp only [repackFuelClause,impSubst,conjunctionSubst,programSubst,inputs2Subst,orderSubst,sucSubst]

theorem repackFuelRowSubst {α β : Type} (count : OTerm α) (ts : α → OTerm β) :
    (repackFuelRow count).subst (fun a => emb (ts a)) = repackFuelRow (count.subst ts) := by
  unfold repackFuelRow repackFuelMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [repackFuelClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem repackFuelRowRename {α β : Type} (count : OTerm α) (j : α → β) :
    (repackFuelRow count).relabel j = repackFuelRow (count.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (repackFuelRow count).subst (fun a => emb (.var (j a))) = _
  rw [repackFuelRowSubst]
  simp only [← termRelabelAsSubst]

theorem repackFuelMatrixWitness {α : Type} (count cap out bound : OTerm α) :
    (repackFuelMatrix count).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![cap,out,bound] : Fin 3 → OTerm α) i))) =
      repackFuelClause count cap out bound := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![cap,out,bound] : Fin 3 → OTerm α) i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (![cap,out,bound] : Fin 3 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold repackFuelMatrix
  rw [he,repackFuelClauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
  rfl

theorem repackFuelRowInstantiate {α : Type} (count : OTerm (α ⊕ Fin 1)) (t : OTerm α) :
    instantiate (repackFuelRow count) (emb t) = repackFuelRow (count.subst (bindTerm t)) := by
  rw [instantiate,bindEmbedding,repackFuelRowSubst]
theorem repackFuelRowSuccessor {α : Type} (count : OTerm (α ⊕ Fin 1)) :
    successorInstance (repackFuelRow count) = repackFuelRow (count.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,repackFuelRowSubst]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
theorem repackFuelRowUse (count cap out bound : OTerm α) (held : D B Γ (repackFuelRow count)) :
    D B Γ (repackFuelClause count cap out bound) := by
  have got := actualFiniteUniversalElimination B α 3 Γ (repackFuelMatrix count)
    (fun i => emb ((![cap,out,bound] : Fin 3 → OTerm α) i)) held
  rw [repackFuelMatrixWitness] at got
  exact got

theorem repackFuelRowIntro (count : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (cap out bound : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (repackFuelClause (count.relabel j) cap out bound)) :
    D B Γ (repackFuelRow count) := by
  unfold repackFuelRow
  apply actualFiniteUniversalIntroduction B α 3 Γ
  let j : α → α ⊕ Fin 3 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 3) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)
#print axioms repackFuelRowUse
#print axioms repackFuelRowIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextRepackFuelSyntaxProofV1
