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
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthSyntaxProofV1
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

def lengthClause {α : Type} (code count folded : OTerm α) : Formula α :=
  (unary poolLength count code ⊓ unary unitFold folded code).imp
    (unary ID1Completion.InternalUnpair.left count folded)
def lengthMatrix {α : Type} (code : OTerm α) : Formula (α ⊕ Fin 2) :=
  lengthClause (code.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))
def lengthRow {α : Type} (code : OTerm α) : Formula α := allBlock (lengthMatrix code)

theorem lengthClauseSubst {α β : Type} (code count folded : OTerm α) (ts : α → OTerm β) :
    (lengthClause code count folded).subst (fun a => emb (ts a)) =
      lengthClause (code.subst ts) (count.subst ts) (folded.subst ts) := by
  simp only [lengthClause,impSubst,conjunctionSubst,unarySubst]
theorem lengthRowSubst {α β : Type} (code : OTerm α) (ts : α → OTerm β) :
    (lengthRow code).subst (fun a => emb (ts a)) = lengthRow (code.subst ts) := by
  unfold lengthRow lengthMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [lengthClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]
theorem lengthRowRename {α β : Type} (code : OTerm α) (j : α → β) :
    (lengthRow code).relabel j = lengthRow (code.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (lengthRow code).subst (fun a => emb (.var (j a))) = _
  rw [lengthRowSubst]
  simp only [← termRelabelAsSubst]
theorem lengthMatrixWitness {α : Type} (code count folded : OTerm α) :
    (lengthMatrix code).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![count,folded] : Fin 2 → OTerm α) i))) =
      lengthClause code count folded := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![count,folded] : Fin 2 → OTerm α) i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (![count,folded] : Fin 2 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold lengthMatrix
  rw [he,lengthClauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
  rfl
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
theorem lengthRowUse (code count folded : OTerm α) (held : D B Γ (lengthRow code)) :
    D B Γ (lengthClause code count folded) := by
  have got := actualFiniteUniversalElimination B α 2 Γ (lengthMatrix code)
    (fun i => emb ((![count,folded] : Fin 2 → OTerm α) i)) held
  rw [lengthMatrixWitness] at got
  exact got
theorem lengthRowIntro (code : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (count folded : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (lengthClause (code.relabel j) count folded)) :
    D B Γ (lengthRow code) := by
  unfold lengthRow
  apply actualFiniteUniversalIntroduction B α 2 Γ
  let j : α → α ⊕ Fin 2 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 2) j Δ (.var (.inr 0)) (.var (.inr 1))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)
#print axioms lengthRowUse
#print axioms lengthRowIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthSyntaxProofV1
