module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof

/-! Frozen target d8a8fdc34eba9f059f74aab8a3e9b7bf03734e8a30db47fdb608b897034a1f42.
Both actual output reports are universally quantified inside the original list induction. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthCodeSyntaxProofV1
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
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
attribute [local irreducible] programGraph

def codeClause {α : Type} (code count : OTerm α) : Formula α :=
  (unary poolLength count code).imp (ltF count (suc code))
def codeMatrix {α : Type} (code : OTerm α) : Formula (α ⊕ Fin 1) :=
  codeClause (code.relabel Sum.inl) (.var (.inr 0))
def codeRow {α : Type} (code : OTerm α) : Formula α := allBlock (codeMatrix code)
theorem codeClauseSubst {α β : Type} (code count : OTerm α) (ts : α → OTerm β) :
    (codeClause code count).subst (fun a => emb (ts a)) = codeClause (code.subst ts) (count.subst ts) := by
  simp only [codeClause,impSubst,unarySubst,orderSubst,sucSubst]
theorem codeRowSubst {α β : Type} (code : OTerm α) (ts : α → OTerm β) :
    (codeRow code).subst (fun a => emb (ts a)) = codeRow (code.subst ts) := by
  unfold codeRow codeMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [codeClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]
theorem codeRowRename {α β : Type} (code : OTerm α) (j : α → β) :
    (codeRow code).relabel j = codeRow (code.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (codeRow code).subst (fun a => emb (.var (j a))) = _
  rw [codeRowSubst]
  simp only [← termRelabelAsSubst]
theorem codeMatrixWitness {α : Type} (code count : OTerm α) :
    (codeMatrix code).subst (Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => emb count)) =
      codeClause code count := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => emb count) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (fun _ : Fin 1 => count) a)) := by
    funext a
    cases a <;> rfl
  unfold codeMatrix
  rw [he,codeClauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
theorem codeRowUse (code count : OTerm α) (held : D B Γ (codeRow code)) : D B Γ (codeClause code count) := by
  have got := actualFiniteUniversalElimination B α 1 Γ (codeMatrix code) (fun _ => emb count) held
  rw [codeMatrixWitness] at got
  exact got
theorem codeRowIntro (code : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (count : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (codeClause (code.relabel j) count)) :
    D B Γ (codeRow code) := by
  unfold codeRow
  apply actualFiniteUniversalIntroduction B α 1 Γ
  let j : α → α ⊕ Fin 1 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 1) j Δ (.var (.inr 0))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)
#print axioms codeRowUse
#print axioms codeRowIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthCodeSyntaxProofV1
