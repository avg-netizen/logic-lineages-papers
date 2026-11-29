module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeWrapTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListInductionDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionSyntaxProof

/-! Fixed original raw-run target SHA-256 ee03109bee4eeacaf3dcb99504a78f63a21e451bfb788e5a5f3440801fafc6b9. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedAnnotationSyntaxProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof
  (actualFiniteUniversalIntroduction actualFiniteUniversalElimination)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListInduction (atCode atIndex)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionSyntaxProof (programSubst consTermSubst emptySubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding)
open ID1Completion.InternalRecursionGraphSyntaxProof (liftSubst witnessLift)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindEmbedding liftBind varBind zSubst sucSubst suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatTypeWrapTargetsV1

attribute [local irreducible] programGraph

def annotationClause {α : Type} (Ann : Program 1) (binders leaf leafTy raw ty : OTerm α) : Formula α :=
  (statLambdaWrapGraph raw binders leaf).imp
    ((statTypeWrapGraph ty binders leafTy).imp (unary Ann ty raw))

def annotationMatrix {α : Type} (Ann : Program 1) (binders leaf leafTy : OTerm α) :
    Formula (α ⊕ Fin 2) :=
  annotationClause Ann (binders.relabel Sum.inl) (leaf.relabel Sum.inl) (leafTy.relabel Sum.inl)
    (.var (.inr 0)) (.var (.inr 1))

def annotationRow {α : Type} (Ann : Program 1) (binders leaf leafTy : OTerm α) : Formula α :=
  allBlock (annotationMatrix Ann binders leaf leafTy)

def annotationMotive {α : Type} (Ann : Program 1) (leaf leafTy : OTerm α) : Formula (α ⊕ Fin 1) :=
  annotationRow Ann (.var (.inr 0)) (leaf.relabel Sum.inl) (leafTy.relabel Sum.inl)

private theorem vectorSubst {α β : Type} (raw : OTerm α) (ts : α → OTerm β) :
    (fun i : Fin 1 => ((![raw] : Fin 1 → OTerm α) i).subst ts) = ![raw.subst ts] := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem clauseSubst {α β : Type} (Ann : Program 1)
    (binders leaf leafTy raw ty : OTerm α) (ts : α → OTerm β) :
    (annotationClause Ann binders leaf leafTy raw ty).subst (fun x => emb (ts x)) =
      annotationClause Ann (binders.subst ts) (leaf.subst ts) (leafTy.subst ts)
        (raw.subst ts) (ty.subst ts) := by
  simp only [annotationClause,impSubst,statLambdaWrapGraph,statTypeWrapGraph,recGraph,unary,
    programSubst,consTermSubst,emptySubst,vectorSubst]

private theorem rowSubst {α β : Type} (Ann : Program 1) (binders leaf leafTy : OTerm α)
    (ts : α → OTerm β) :
    (annotationRow Ann binders leaf leafTy).subst (fun x => emb (ts x)) =
      annotationRow Ann (binders.subst ts) (leaf.subst ts) (leafTy.subst ts) := by
  unfold annotationRow annotationMatrix
  rw [allBlockSubst,liftedEmbedding]
  simp only [clauseSubst,liftSubst,Term.subst,Sum.elim_inr]

theorem annotationRowRename {α β : Type} (Ann : Program 1) (binders leaf leafTy : OTerm α) (j : α → β) :
    (annotationRow Ann binders leaf leafTy).relabel j =
      annotationRow Ann (binders.relabel j) (leaf.relabel j) (leafTy.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (annotationRow Ann binders leaf leafTy).subst (fun x => emb (.var (j x))) = _
  rw [rowSubst]
  simp only [← termRelabelAsSubst]

theorem annotationMotiveCode {α : Type} (Ann : Program 1) (binders leaf leafTy : OTerm α) :
    atCode (annotationMotive Ann leaf leafTy) binders = annotationRow Ann binders leaf leafTy := by
  rw [atCode,instantiate,bindEmbedding,annotationMotive,rowSubst]
  simp only [liftBind,varBind]

theorem annotationMotiveIndex {α : Type} (Ann : Program 1) (leaf leafTy : OTerm α) (i : Fin 3) :
    atIndex (annotationMotive Ann leaf leafTy) i =
      annotationRow Ann (.var (.inr i)) (leaf.relabel Sum.inl) (leafTy.relabel Sum.inl) := by
  rw [atIndex,annotationMotive,annotationRowRename]
  simp only [Term.relabel_relabel,Term.relabel]
  rfl

private theorem matrixWitness {α : Type} (Ann : Program 1) (binders leaf leafTy raw ty : OTerm α) :
    (annotationMatrix Ann binders leaf leafTy).subst
      (Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![raw,ty] : Fin 2 → OTerm α) i))) =
        annotationClause Ann binders leaf leafTy raw ty := by
  have he : Sum.elim FirstOrder.Language.Term.var (fun i => emb ((![raw,ty] : Fin 2 → OTerm α) i)) =
      (fun x => emb (Sum.elim FirstOrder.Language.Term.var (![raw,ty] : Fin 2 → OTerm α) x)) := by
    funext x
    cases x <;> rfl
  unfold annotationMatrix
  rw [he,clauseSubst]
  simp only [witnessLift,Term.subst,Sum.elim_inr]
  rfl

theorem annotationRowUse {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Ann : Program 1) (binders leaf leafTy raw ty : OTerm α)
    (held : D B Γ (annotationRow Ann binders leaf leafTy)) :
    D B Γ (annotationClause Ann binders leaf leafTy raw ty) := by
  have h := actualFiniteUniversalElimination B α 2 Γ (annotationMatrix Ann binders leaf leafTy)
    (fun i => emb ((![raw,ty] : Fin 2 → OTerm α) i)) held
  rw [matrixWitness] at h
  exact h

theorem annotationRowIntro {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (Ann : Program 1) (binders leaf leafTy : OTerm α)
    (step : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (raw ty : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (annotationClause Ann (binders.relabel j) (leaf.relabel j) (leafTy.relabel j) raw ty)) :
    D B Γ (annotationRow Ann binders leaf leafTy) := by
  unfold annotationRow
  apply actualFiniteUniversalIntroduction B α 2 Γ
  let j : α → α ⊕ Fin 2 := Sum.inl
  let Δ := Γ.map (fun f => f.relabel j)
  exact step (α ⊕ Fin 2) j Δ (.var (.inr 0)) (.var (.inr 1))
    (fun f mem => List.mem_map.mpr ⟨f,mem,rfl⟩)

#print axioms annotationRowUse
#print axioms annotationRowIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedAnnotationSyntaxProofV1
