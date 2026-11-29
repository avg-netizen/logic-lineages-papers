module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof

/-! Object induction syntax for the original address-slot count bound. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding varBind suc sucSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)

attribute [local irreducible] programGraph

def mapCounts {α : Type} (L : Program 3) (types : List Nat)
    (raw ctx mapped sourceCount targetCount : OTerm α) : Formula α :=
  programGraph (addressSlots L types) mapped ![raw,ctx] ⊓
    (unary poolLength sourceCount raw ⊓ unary poolLength targetCount mapped)

def countClause {α : Type} (L : Program 3) (types : List Nat)
    (raw ctx mapped sourceCount targetCount : OTerm α) : Formula α :=
  (mapCounts L types raw ctx mapped sourceCount targetCount).imp (ltF targetCount (suc sourceCount))

def countMatrix {α : Type} (L : Program 3) (types : List Nat) (raw : OTerm α) : Formula (α ⊕ Fin 4) :=
  countClause L types (raw.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))

def countRow {α : Type} (L : Program 3) (types : List Nat) (raw : OTerm α) : Formula α :=
  allBlock (countMatrix L types raw)

def countMotive {α : Type} (L : Program 3) (types : List Nat) : Formula (α ⊕ Fin 1) :=
  countRow L types (.var (.inr 0))

private theorem vectorTwo {α β : Type} (a b : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 2 => ((![a,b] : Fin 2 → OTerm α) i).subst ts) = ![a.subst ts,b.subst ts] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem countClauseSubst {α β : Type} (L : Program 3) (types : List Nat)
    (raw ctx mapped sourceCount targetCount : OTerm α) (ts : α → OTerm β) :
    (countClause L types raw ctx mapped sourceCount targetCount).subst (fun a => emb (ts a)) =
      countClause L types (raw.subst ts) (ctx.subst ts) (mapped.subst ts) (sourceCount.subst ts) (targetCount.subst ts) := by
  simp only [countClause,mapCounts,impSubst,conjunctionSubst,programSubst,vectorTwo,
    unarySubst,orderSubst,sucSubst]

private theorem countRowSubst {α β : Type} (L : Program 3) (types : List Nat) (raw : OTerm α) (ts : α → OTerm β) :
    (countRow L types raw).subst (fun a => emb (ts a)) = countRow L types (raw.subst ts) := by
  unfold countRow countMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [countClauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem countRowRename {α β : Type} (L : Program 3) (types : List Nat) (raw : OTerm α) (j : α → β) :
    (countRow L types raw).relabel j = countRow L types (raw.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (countRow L types raw).subst (fun a => emb (.var (j a))) = _
  rw [countRowSubst]
  simp only [← termRelabelAsSubst]

theorem countAtCode {α : Type} (L : Program 3) (types : List Nat) (raw : OTerm α) :
    atCode (countMotive (α := α) L types) raw = countRow L types raw := by
  rw [atCode,instantiate,bindEmbedding,countMotive,countRowSubst]
  simp only [varBind]

theorem countAtIndex {α : Type} (L : Program 3) (types : List Nat) (i : Fin 3) :
    atIndex (countMotive (α := α) L types) i = countRow L types (.var (.inr i)) := by
  unfold atIndex countMotive
  rw [countRowRename]
  rfl

private theorem matrixWitness {α : Type} (L : Program 3) (types : List Nat) (raw ctx mapped l r : OTerm α) :
    (countMatrix L types raw).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![ctx,mapped,l,r] : Fin 4 → OTerm α) i))) =
      countClause L types raw ctx mapped l r := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![ctx,mapped,l,r] : Fin 4 → OTerm α) i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var (![ctx,mapped,l,r] : Fin 4 → OTerm α) a)) := by
    funext a
    cases a <;> rfl
  unfold countMatrix
  rw [he,countClauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
  rfl

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem countUse (L : Program 3) (types : List Nat) (raw ctx mapped l r : OTerm α) (h : D B Γ (countRow L types raw)) :
    D B Γ (countClause L types raw ctx mapped l r) := by
  have got := actualFiniteUniversalElimination B α 4 Γ (countMatrix L types raw)
    (fun i => emb ((![ctx,mapped,l,r] : Fin 4 → OTerm α) i)) h
  rw [matrixWitness] at got
  exact got

theorem countIntro (L : Program 3) (types : List Nat) (raw : OTerm α)
    (make : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ctx mapped l r : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (countClause L types (raw.relabel j) ctx mapped l r)) :
    D B Γ (countRow L types raw) := by
  unfold countRow
  apply actualFiniteUniversalIntroduction B α 4 Γ
  let j : α → α ⊕ Fin 4 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact make (α ⊕ Fin 4) j Δ (.var (.inr 0)) (.var (.inr 1)) (.var (.inr 2)) (.var (.inr 3))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

#print axioms countUse
#print axioms countIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedCountSyntaxProofV1
