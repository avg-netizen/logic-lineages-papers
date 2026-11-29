module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderTargetsV1

public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Fixed original raw-run target SHA-256 4910852f7c25be7fee83e5c885a8a3bbd3c4f908399dc59da01ec8f25e0d215b. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
  (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonSyntaxProof (orderSubst)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind zSubst sucSubst suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

attribute [local irreducible] programGraph

def orderClause {α : Type} (binders leaf leafTy raw ty : OTerm α) : Formula α :=
  (statLambdaWrapGraph raw binders leaf).imp
    ((statLambdaWrapGraph ty binders leafTy).imp (ltF raw (suc ty)))

def orderMatrix {α : Type} (binders leaf leafTy : OTerm α) :
    Formula (α ⊕ Fin 2) :=
  orderClause (binders.relabel Sum.inl) (leaf.relabel Sum.inl) (leafTy.relabel Sum.inl)
    (.var (.inr 0)) (.var (.inr 1))

def orderRow {α : Type} (binders leaf leafTy : OTerm α) : Formula α :=
  allBlock (orderMatrix binders leaf leafTy)

def orderMotive {α : Type} (leaf leafTy : OTerm α) : Formula (α ⊕ Fin 1) :=
  orderRow (.var (.inr 0)) (leaf.relabel Sum.inl) (leafTy.relabel Sum.inl)

private theorem clauseSubst {α β : Type} (binders leaf leafTy raw ty : OTerm α) (ts : α → OTerm β) :
    (orderClause binders leaf leafTy raw ty).subst (fun x => emb (ts x)) =
      orderClause (binders.subst ts) (leaf.subst ts) (leafTy.subst ts)
        (raw.subst ts) (ty.subst ts) := by
  simp only [orderClause,impSubst,statLambdaWrapGraph,recGraph,programSubst,consTermSubst,emptySubst,orderSubst,sucSubst]

private theorem rowSubst {α β : Type} (binders leaf leafTy : OTerm α)
    (ts : α → OTerm β) :
    (orderRow binders leaf leafTy).subst (fun x => emb (ts x)) =
      orderRow (binders.subst ts) (leaf.subst ts) (leafTy.subst ts) := by
  unfold orderRow orderMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [clauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem orderRowRename {α β : Type} (binders leaf leafTy : OTerm α) (j : α → β) :
    (orderRow binders leaf leafTy).relabel j =
      orderRow (binders.relabel j) (leaf.relabel j) (leafTy.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (orderRow binders leaf leafTy).subst (fun x => emb (.var (j x))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

theorem orderMotiveCode {α : Type} (binders leaf leafTy : OTerm α) :
    atCode (orderMotive leaf leafTy) binders = orderRow binders leaf leafTy := by
  rw [atCode,instantiate,bindEmbedding,orderMotive,rowSubst]
  simp only [liftBind,varBind]

theorem orderMotiveIndex {α : Type} (leaf leafTy : OTerm α) (i : Fin 3) :
    atIndex (orderMotive leaf leafTy) i =
      orderRow (.var (.inr i)) (leaf.relabel Sum.inl) (leafTy.relabel Sum.inl) := by
  rw [atIndex,orderMotive,orderRowRename]
  simp only [Term.relabel_relabel,Term.relabel]
  rfl

private theorem matrixWitness {α : Type} (binders leaf leafTy raw ty : OTerm α) :
    (orderMatrix binders leaf leafTy).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![raw,ty] : Fin 2 → OTerm α) i))) =
        orderClause binders leaf leafTy raw ty := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![raw,ty] : Fin 2 → OTerm α) i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var (![raw,ty] : Fin 2 → OTerm α) x)) := by
    funext x
    cases x <;> rfl
  unfold orderMatrix
  rw [he,clauseSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr]
  rfl

theorem orderRowUse {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (binders leaf leafTy raw ty : OTerm α)
    (held : D B Γ (orderRow binders leaf leafTy)) :
    D B Γ (orderClause binders leaf leafTy raw ty) := by
  have h := actualFiniteUniversalElimination B α 2 Γ (orderMatrix binders leaf leafTy)
    (fun i => emb ((![raw,ty] : Fin 2 → OTerm α) i)) held
  rw [matrixWitness] at h
  exact h

theorem orderRowIntro {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (binders leaf leafTy : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (raw ty : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (orderClause (binders.relabel j) (leaf.relabel j) (leafTy.relabel j) raw ty)) :
    D B Γ (orderRow binders leaf leafTy) := by
  unfold orderRow
  apply actualFiniteUniversalIntroduction B α 2 Γ
  let j : α → α ⊕ Fin 2 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 2) j Δ (.var (.inr 0)) (.var (.inr 1))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

#print axioms orderRowUse
#print axioms orderRowIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderSyntaxProofV1
