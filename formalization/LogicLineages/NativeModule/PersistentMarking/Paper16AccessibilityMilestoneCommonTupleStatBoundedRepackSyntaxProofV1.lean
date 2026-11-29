module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundOpenAboveSentenceProof

/-! Frozen target20c3c1042601fbe8ff66073da6d93cedfcbef598d88183d95293aea4b3a1f9c9.
The head and both actual outputs are quantified inside the object code row. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackSyntaxProofV1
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
open NumberedWindowInternalFunctionalRawRepack (repack)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackTargetsV1
open Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackEntriesProofV1 (entriesBelowSubst)
attribute [local irreducible] programGraph

private theorem inputs2Subst {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

def boundClause {α : Type} (code cap count raw bound : OTerm α) : Formula α :=
  (entriesBelow code cap ⊓ (unary poolLength count code ⊓
    (unary repack raw code ⊓ programGraph statRepeat bound ![count,cap]))).imp
      (ltF raw (suc bound))
def boundMatrix {α : Type} (code : OTerm α) : Formula (α ⊕ Fin 4) :=
  boundClause (code.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))
    (.var (.inr 2)) (.var (.inr 3))
def boundRow {α : Type} (code : OTerm α) : Formula α := allBlock (boundMatrix code)

theorem boundClauseSubst {α β : Type} (code cap count raw bound : OTerm α) (ts : α → OTerm β) :
    (boundClause code cap count raw bound).subst (fun a => emb (ts a)) =
      boundClause (code.subst ts) (cap.subst ts) (count.subst ts) (raw.subst ts) (bound.subst ts) := by
  simp only [boundClause,impSubst,conjunctionSubst,entriesBelowSubst,unarySubst,
    programSubst,inputs2Subst,orderSubst,sucSubst]


theorem boundRowSubst {α β : Type} (code : OTerm α) (ts : α → OTerm β) :
    (boundRow code).subst (fun a => emb (ts a)) = boundRow (code.subst ts) := by
  unfold boundRow boundMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [boundClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem boundRowRename {α β : Type} (code : OTerm α) (j : α → β) :
    (boundRow code).relabel j = boundRow (code.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (boundRow code).subst (fun a => emb (.var (j a))) = _
  rw [boundRowSubst]
  simp only [← termRelabelAsSubst]

theorem boundMatrixWitness {α : Type} (code cap count raw bound : OTerm α) :
    (boundMatrix code).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![cap,count,raw,bound] : Fin 4 → OTerm α) i))) =
      boundClause code cap count raw bound := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![cap,count,raw,bound] : Fin 4 → OTerm α) i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (![cap,count,raw,bound] : Fin 4 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold boundMatrix
  rw [he,boundClauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
  rfl

theorem boundRowInstantiate {α : Type} (code : OTerm (α ⊕ Fin 1)) (t : OTerm α) :
    instantiate (boundRow code) (emb t) = boundRow (code.subst (bindTerm t)) := by
  rw [instantiate,bindEmbedding,boundRowSubst]
theorem boundRowSuccessor {α : Type} (code : OTerm (α ⊕ Fin 1)) :
    successorInstance (boundRow code) = boundRow (code.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,boundRowSubst]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
theorem boundRowUse (code cap count raw bound : OTerm α) (held : D B Γ (boundRow code)) :
    D B Γ (boundClause code cap count raw bound) := by
  have got := actualFiniteUniversalElimination B α 4 Γ (boundMatrix code)
    (fun i => emb ((![cap,count,raw,bound] : Fin 4 → OTerm α) i)) held
  rw [boundMatrixWitness] at got
  exact got

theorem boundRowIntro (code : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (cap count raw bound : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (boundClause (code.relabel j) cap count raw bound)) :
    D B Γ (boundRow code) := by
  unfold boundRow
  apply actualFiniteUniversalIntroduction B α 4 Γ
  let j : α → α ⊕ Fin 4 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 4) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)
#print axioms boundRowUse
#print axioms boundRowIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBoundedRepackSyntaxProofV1
