module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof

/-! Object syntax for the equality-indicator fold equivalence. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding varBind)
open ID1Completion.SourceComputabilityCompletion.SixSol20261113.Erasure.SortWeightedDefinitions (weighted)
open NumberedWindowInternalLiteralCount (entryCount)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneWrappedJoinedStatSortTargetsV1 (statEntryWeight)

attribute [local irreducible] programGraph

def entryClause {α : Type} (code key count : OTerm α) : Formula α :=
  (programGraph entryCount count ![code,key]).imp
    (programGraph (weighted statEntryWeight) count ![code,key])

def entryMatrix {α : Type} (code : OTerm α) : Formula (α ⊕ Fin 2) :=
  entryClause (code.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))

def entryRow {α : Type} (code : OTerm α) : Formula α := allBlock (entryMatrix code)

def entryMotive {α : Type} : Formula (α ⊕ Fin 1) := entryRow (.var (.inr 0))

private theorem tapeTwo {α : Type} (a b : OTerm α) :
    (![a,b] : Fin 2 → OTerm α) = Fin.cons a (Fin.cons b Fin.elim0) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem entryClauseSubst {α β : Type} (code key count : OTerm α) (ts : α → OTerm β) :
    (entryClause code key count).subst (fun a => emb (ts a)) =
      entryClause (code.subst ts) (key.subst ts) (count.subst ts) := by
  simp only [entryClause,impSubst,tapeTwo,programSubst,consTermSubst,emptySubst]

private theorem entryRowSubst {α β : Type} (code : OTerm α) (ts : α → OTerm β) :
    (entryRow code).subst (fun a => emb (ts a)) = entryRow (code.subst ts) := by
  unfold entryRow entryMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [entryClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem entryRowRename {α β : Type} (code : OTerm α) (j : α → β) :
    (entryRow code).relabel j = entryRow (code.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (entryRow code).subst (fun a => emb (.var (j a))) = _
  rw [entryRowSubst]
  simp only [← termRelabelAsSubst]

theorem entryAtCode {α : Type} (code : OTerm α) :
    atCode (entryMotive (α := α)) code = entryRow code := by
  rw [atCode,instantiate,bindEmbedding,entryMotive,entryRowSubst]
  simp only [varBind]

theorem entryAtIndex {α : Type} (i : Fin 3) :
    atIndex (entryMotive (α := α)) i = entryRow (.var (.inr i)) := by
  unfold atIndex entryMotive
  rw [entryRowRename]
  rfl

private theorem matrixWitness {α : Type} (code key count : OTerm α) :
    (entryMatrix code).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![key,count] : Fin 2 → OTerm α) i))) =
      entryClause code key count := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![key,count] : Fin 2 → OTerm α) i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (![key,count] : Fin 2 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold entryMatrix
  rw [he,entryClauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
  rfl

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem entryUse (code key count : OTerm α) (h : D B Γ (entryRow code)) : D B Γ (entryClause code key count) := by
  have got := actualFiniteUniversalElimination B α 2 Γ (entryMatrix code)
    (fun i => emb ((![key,count] : Fin 2 → OTerm α) i)) h
  rw [matrixWitness] at got
  exact got

theorem entryIntro (code : OTerm α)
    (make : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (key count : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (entryClause (code.relabel j) key count)) : D B Γ (entryRow code) := by
  unfold entryRow
  apply actualFiniteUniversalIntroduction B α 2 Γ
  let j : α → α ⊕ Fin 2 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact make (α ⊕ Fin 2) j Δ (.var (.inr 0)) (.var (.inr 1))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

#print axioms entryUse
#print axioms entryIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSortSyntaxProofV1
