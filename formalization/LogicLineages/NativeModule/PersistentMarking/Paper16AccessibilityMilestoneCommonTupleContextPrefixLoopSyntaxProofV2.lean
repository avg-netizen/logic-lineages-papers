module
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalMultiplicationLawsProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopTargetsV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationFusionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunShapeMotiveProof

/-! Exact full-language index invariant for original paired prefix. Target881b3f7d587cbf09766e8d71d5c23c6fd09e88c58c672c9355d0bd694a4bccf7. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopSyntaxProofV2
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindTerm bindEmbedding nextEmbedding nextTerm sucSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionSyntaxProof
open ID1Completion.InternalRecursionClosureSyntaxProof
open ID1Completion.InternalRawListRecursionSyntaxProof
open ID1Completion.InternalSourceIntroductionSyntaxProof
open ID1Completion.InternalFiniteBlocksSubstitutionProof
open ID1Completion.InternalAdditionLawsProof (impSubst addSubst)
open ID1Completion.InternalMultiplicationLawsProof (mulSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralTickIterationMotiveProof (tickLoop)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (skipOne pairedPrefix)
attribute [local irreducible] programGraph

private theorem inputs2Subst {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
private theorem inputs3Subst {α β : Type} (a b c : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 3 => ((![a,b,c] : Fin 3 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts,c.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j))) i
private theorem rawConsSubst {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (rawCons a b).subst ts = rawCons (a.subst ts) (b.subst ts) := by
  simp only [rawCons,pairTerm,addSubst,mulSubst,sucSubst]

def prefixClause {α : Type} (count left right out : OTerm α) : Formula α :=
  (programGraph (tickLoop skipOne) out ![count,rawCons left right]).imp
    (programGraph pairedPrefix out ![count,left,right])
def prefixMatrix {α : Type} (count : OTerm α) : Formula (α ⊕ Fin 3) :=
  prefixClause (count.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))
def prefixRow {α : Type} (count : OTerm α) : Formula α := allBlock (prefixMatrix count)

theorem prefixClauseSubst {α β : Type} (count left right out : OTerm α) (ts : α → OTerm β) :
    (prefixClause count left right out).subst (fun a => emb (ts a)) =
      prefixClause (count.subst ts) (left.subst ts) (right.subst ts) (out.subst ts) := by
  simp only [prefixClause,impSubst,programSubst,inputs2Subst,inputs3Subst,rawConsSubst]

theorem prefixRowSubst {α β : Type} (count : OTerm α) (ts : α → OTerm β) :
    (prefixRow count).subst (fun a => emb (ts a)) = prefixRow (count.subst ts) := by
  unfold prefixRow prefixMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [prefixClauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem prefixRowRename {α β : Type} (count : OTerm α) (j : α → β) :
    (prefixRow count).relabel j = prefixRow (count.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (prefixRow count).subst (fun a => emb (.var (j a))) = _
  rw [prefixRowSubst]
  simp only [← termRelabelAsSubst]

theorem prefixMatrixWitness {α : Type} (count left right out : OTerm α) :
    (prefixMatrix count).subst (Sum.elim Term.var (fun i => emb ((![left,right,out] : Fin 3 → OTerm α) i))) =
      prefixClause count left right out := by
  have he : Sum.elim Term.var (fun i => emb ((![left,right,out] : Fin 3 → OTerm α) i)) =
      (fun a => emb (Sum.elim Term.var (![left,right,out] : Fin 3 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold prefixMatrix
  rw [he,prefixClauseSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr]
  rfl

theorem prefixRowInstantiate {α : Type} (count : OTerm (α ⊕ Fin 1)) (t : OTerm α) :
    instantiate (prefixRow count) (emb t) = prefixRow (count.subst (bindTerm t)) := by
  rw [instantiate,bindEmbedding,prefixRowSubst]
theorem prefixRowSuccessor {α : Type} (count : OTerm (α ⊕ Fin 1)) :
    successorInstance (prefixRow count) = prefixRow (count.subst nextTerm) := by
  rw [successorInstance,nextEmbedding,prefixRowSubst]

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
theorem prefixRowUse (count left right out : OTerm α) (held : D B Γ (prefixRow count)) :
    D B Γ (prefixClause count left right out) := by
  have h := actualFiniteUniversalElimination B α 3 Γ (prefixMatrix count)
    (fun i => emb ((![left,right,out] : Fin 3 → OTerm α) i)) held
  rw [prefixMatrixWitness] at h
  exact h

theorem prefixRowIntro (count : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (left right out : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (prefixClause (count.relabel j) left right out)) :
    D B Γ (prefixRow count) := by
  unfold prefixRow
  apply actualFiniteUniversalIntroduction B α 3 Γ
  let j : α → α ⊕ Fin 3 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 3) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)
#print axioms prefixRowUse
#print axioms prefixRowIntro
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopSyntaxProofV2
