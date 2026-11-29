module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapScopeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst addSubst)
open ID1Completion.InternalClosedProgramsBindingProof (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb bindEmbedding varBind sucSubst)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathSuccessfulAdvanceGraphSyntaxProof (unarySubst)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

attribute [local irreducible] programGraph

private theorem wrapSubst {α β : Type} (raw binders leaf : OTerm α) (ts : α → OTerm β) :
    (statLambdaWrapGraph raw binders leaf).subst (fun a => emb (ts a)) =
      statLambdaWrapGraph (raw.subst ts) (binders.subst ts) (leaf.subst ts) := by
  simp only [statLambdaWrapGraph,recGraph,programSubst]
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i

private theorem trueColumnSubst {α β : Type} (M : Program 3) (arg depth raw out : OTerm α) (ts : α → OTerm β) :
    (matrixColumnReport true M arg depth raw out).subst (fun a => emb (ts a)) =
      matrixColumnReport true M (arg.subst ts) (depth.subst ts) (raw.subst ts) (out.subst ts) := by
  simp only [matrixColumnReport,if_true,programSubst,sucSubst]
  congr 1
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))) i

private theorem clauseSubst {α β : Type} (M : Program 3)
    (binders arg depth raw leaf image mapped count : OTerm α) (ts : α → OTerm β) :
    (statWrapMatrixClause M binders arg depth raw leaf image mapped count).subst (fun a => emb (ts a)) =
      statWrapMatrixClause M (binders.subst ts) (arg.subst ts) (depth.subst ts) (raw.subst ts)
        (leaf.subst ts) (image.subst ts) (mapped.subst ts) (count.subst ts) := by
  simp only [statWrapMatrixClause,statWrapMatrixFacts,impSubst,conjunctionSubst,wrapSubst,unarySubst,
    trueColumnSubst,addSubst]

private theorem rowSubst {α β : Type} (M : Program 3) (binders : OTerm α) (ts : α → OTerm β) :
    (statWrapMatrixRow M binders).subst (fun a => emb (ts a)) = statWrapMatrixRow M (binders.subst ts) := by
  unfold statWrapMatrixRow statWrapMatrixBody
  rw [allBlockSubst,liftedEmbedding]
  simp only [clauseSubst,liftSubst,FirstOrder.Language.Term.subst,Sum.elim_inr]

theorem statWrapMatrixRowRename {α β : Type} (M : Program 3) (binders : OTerm α) (j : α → β) :
    (statWrapMatrixRow M binders).relabel j = statWrapMatrixRow M (binders.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (statWrapMatrixRow M binders).subst (fun a => emb (.var (j a))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

def statWrapInvariant {α : Type} (M : Program 3) : Formula (α ⊕ Fin 1) :=
  statWrapMatrixRow M (.var (.inr 0))

theorem statWrapAtCode {α : Type} (M : Program 3) (code : OTerm α) :
    atCode (statWrapInvariant M) code = statWrapMatrixRow M code := by
  rw [atCode,instantiate,bindEmbedding,statWrapInvariant,rowSubst]
  simp only [varBind]

theorem statWrapAtIndex {α : Type} (M : Program 3) (i : Fin 3) :
    atIndex (statWrapInvariant (α:=α) M) i = statWrapMatrixRow M (.var (.inr i)) := by
  unfold atIndex statWrapInvariant
  rw [statWrapMatrixRowRename]
  rfl

private theorem matrixWitness {α : Type} (M : Program 3) (binders : OTerm α) (v : Fin 7 → OTerm α) :
    (statWrapMatrixBody M binders).subst (Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i))) =
      statWrapMatrixClause M binders (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb (v i)) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var v a)) := by
    funext a
    cases a <;> rfl
  unfold statWrapMatrixBody
  rw [he,clauseSubst]
  simp only [witnessLift,FirstOrder.Language.Term.subst,Sum.elim_inr]
  rfl

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem statWrapMatrixRowUse (M : Program 3) (binders : OTerm α) (v : Fin 7 → OTerm α)
    (held : D B Γ (statWrapMatrixRow M binders)) :
    D B Γ (statWrapMatrixClause M binders (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have got := actualFiniteUniversalElimination B α 7 Γ (statWrapMatrixBody M binders) (fun i => emb (v i)) held
  rw [matrixWitness] at got
  exact got

theorem statWrapMatrixRowIntro (M : Program 3) (binders : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : Fin 7 → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (statWrapMatrixClause M (binders.relabel j) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6))) :
    D B Γ (statWrapMatrixRow M binders) := by
  unfold statWrapMatrixRow
  apply actualFiniteUniversalIntroduction B α 7 Γ
  let j : α → α ⊕ Fin 7 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 7) j Δ (fun i => .var (.inr i))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

#print axioms statWrapMatrixRowRename
#print axioms statWrapAtCode
#print axioms statWrapAtIndex
#print axioms statWrapMatrixRowUse
#print axioms statWrapMatrixRowIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapScopeProofV1
