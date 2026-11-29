module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof

/-! Frozen target7d957d63f18f5a0cdb9eac44bf2baf094cedade59b2b613b96948163dd00205b.
The head and both actual outputs are quantified inside the object count row. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeSyntaxProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindTerm bindEmbedding nextEmbedding nextTerm suc sucSubst zSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1 (statWitnessWrapGraph)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (consTermSubst emptySubst)
open NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof (rawConsSubst packedBodySubst)
attribute [local irreducible] programGraph

private theorem inputs2Subst {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

def sizeClause {α : Type} (count h H out bound : OTerm α) : Formula α :=
  (ltF H (suc (rootWitnessTerm (markPayload (suc h)))) ⊓
    (statWitnessWrapGraph out count H ⊓ programGraph wrappedFuelLoop bound ![count,h])).imp
      (ltF out (suc bound))
def sizeMatrix {α : Type} (count : OTerm α) : Formula (α ⊕ Fin 4) :=
  sizeClause (count.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))
    (.var (.inr 2)) (.var (.inr 3))
def sizeRow {α : Type} (count : OTerm α) : Formula α := allBlock (sizeMatrix count)

theorem sizeClauseSubst {α β : Type} (count h H out bound : OTerm α) (ts : α → OTerm β) :
    (sizeClause count h H out bound).subst (fun a => emb (ts a)) =
      sizeClause (count.subst ts) (h.subst ts) (H.subst ts) (out.subst ts) (bound.subst ts) := by
  simp only [sizeClause,impSubst,conjunctionSubst,statWitnessWrapGraph,recGraph,programSubst,
    inputs2Subst,consTermSubst,emptySubst,orderSubst,sucSubst,rootWitnessTerm,markPayload,
    packedBody,rawConsSubst,zSubst]

theorem sizeRowSubst {α β : Type} (count : OTerm α) (ts : α → OTerm β) :
    (sizeRow count).subst (fun a => emb (ts a)) = sizeRow (count.subst ts) := by
  unfold sizeRow sizeMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [sizeClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem sizeRowRename {α β : Type} (count : OTerm α) (j : α → β) :
    (sizeRow count).relabel j = sizeRow (count.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (sizeRow count).subst (fun a => emb (.var (j a))) = _
  rw [sizeRowSubst]
  simp only [← termRelabelAsSubst]

theorem sizeMatrixWitness {α : Type} (count h H out bound : OTerm α) :
    (sizeMatrix count).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![h,H,out,bound] : Fin 4 → OTerm α) i))) =
      sizeClause count h H out bound := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![h,H,out,bound] : Fin 4 → OTerm α) i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (![h,H,out,bound] : Fin 4 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold sizeMatrix
  rw [he,sizeClauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
  rfl

theorem sizeRowInstantiate {α : Type} (count : OTerm (α ⊕ Fin 1)) (t : OTerm α) :
    instantiate (sizeRow count) (emb t) = sizeRow (count.subst (bindTerm t)) := by
  rw [instantiate,bindEmbedding,sizeRowSubst]
theorem sizeRowSuccessor {α : Type} (count : OTerm (α ⊕ Fin 1)) :
    successorInstance (sizeRow count) = sizeRow (count.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,sizeRowSubst]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
theorem sizeRowUse (count h H out bound : OTerm α) (held : D B Γ (sizeRow count)) :
    D B Γ (sizeClause count h H out bound) := by
  have got := actualFiniteUniversalElimination B α 4 Γ (sizeMatrix count)
    (fun i => emb ((![h,H,out,bound] : Fin 4 → OTerm α) i)) held
  rw [sizeMatrixWitness] at got
  exact got

theorem sizeRowIntro (count : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (h H out bound : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (sizeClause (count.relabel j) h H out bound)) :
    D B Γ (sizeRow count) := by
  unfold sizeRow
  apply actualFiniteUniversalIntroduction B α 4 Γ
  let j : α → α ⊕ Fin 4 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 4) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)
#print axioms sizeRowUse
#print axioms sizeRowIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeSyntaxProofV1
