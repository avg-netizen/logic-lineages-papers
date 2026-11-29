module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalDerivationRenamingSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTermSubstitutionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Binding and scope laws for frozen class-motive target0a2220adf54ceb3dcfdceaddfee423ba01699e43d04cdca0f05c59d5c40bb4a3. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveSyntaxProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (emb bindTerm bindEmbedding liftBind varBind eqn)
open ID1Completion.InternalDerivationRenamingSyntaxProof (instantiateRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalTermSubstitutionSyntaxProof (formulaSubstComposition onTermSubst)
open ID1Completion.InternalRecursionClosureSyntaxProof (liftedEmbedding)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalBinderTransportProof (actualRelabelSubstitution)
open ID1Completion.InternalBinderTransportSyntaxProof (formulaSubstVar)
open NumberedWindowInternalLiteralEnrichedEdgeReversalProof (edgeRename)
open Paper16AccessibilityMilestoneCommonTupleClassMotiveTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

def motiveSubst {α β : Type} (θ : Formula (α ⊕ Fin 1)) (ts : α → OTerm β) : Formula (β ⊕ Fin 1) :=
  θ.subst (fun a => emb (Sum.elim (fun x => (ts x).relabel Sum.inl)
    (fun i : Fin 1 => (.var (.inr i) : OTerm (β ⊕ Fin 1))) a))

theorem motiveAtRename {β : Type} (θ : Formula (α ⊕ Fin 1)) (x : OTerm α) (j : α → β) :
    (motiveAt θ x).relabel j = motiveAt (motiveRename θ j) (x.relabel j) := by
  unfold motiveAt motiveRename
  rw [instantiateRename]
  congr 1
  exact (ID1Completion.InternalSourceInversionSupportProof.onTermRelabel arithmeticEmbedding j x).symm

theorem motiveRenameCompose {β γ : Type} (θ : Formula (α ⊕ Fin 1))
    (j : α → β) (k : β → γ) :
    motiveRename (motiveRename θ j) k = motiveRename θ (k ∘ j) := by
  unfold motiveRename
  rw [formulaRelabelComposition]
  congr 1
  funext a
  cases a <;> rfl

theorem motiveAtSubst {β : Type} (θ : Formula (α ⊕ Fin 1)) (x : OTerm α) (ts : α → OTerm β) :
    (motiveAt θ x).subst (fun a => emb (ts a)) = motiveAt (motiveSubst θ ts) (x.subst ts) := by
  unfold motiveAt motiveSubst instantiate
  rw [bindEmbedding,formulaSubstComposition,bindEmbedding,formulaSubstComposition]
  congr 1
  funext a
  cases a with
  | inl a =>
    simp only [bindTerm,Sum.elim_inl,← onTermSubst,Term.subst]
    congr 1
    exact (liftBind (ts a) (x.subst ts)).symm
  | inr i =>
    simp only [bindTerm,Sum.elim_inr,← onTermSubst,Term.subst]

theorem motiveSubstRename (θ : Formula (α ⊕ Fin 1)) {β : Type} (j : α → β) :
    motiveSubst θ (fun a => (.var (j a) : OTerm β)) = motiveRename θ j := by
  rw [motiveRename,formulaRelabelAsSubst]
  unfold motiveSubst
  congr 1
  funext a
  cases a <;> rfl

theorem motiveRenameBind (θ : Formula (α ⊕ Fin 1)) (t : OTerm α) :
    motiveSubst (motiveRename θ (Sum.inl : α → α ⊕ Fin 1)) (bindTerm t) = θ := by
  unfold motiveSubst motiveRename
  rw [actualRelabelSubstitution]
  have same : (fun a => emb (Sum.elim (fun x => ((bindTerm t) x).relabel Sum.inl)
      (fun i : Fin 1 => (.var (.inr i) : OTerm (α ⊕ Fin 1)))
      ((Sum.map (Sum.inl : α → α ⊕ Fin 1) id) a))) = Term.var := by
    funext a
    cases a <;> rfl
  exact (congrArg (fun σ => θ.subst σ) same).trans (formulaSubstVar θ)

theorem motiveAtEqual (θ : Formula (α ⊕ Fin 1)) (x y : OTerm α)
    (same : D B Γ (eqn x y)) (held : D B Γ (motiveAt θ x)) : D B Γ (motiveAt θ y) := by
  obtain ⟨e⟩ := same
  obtain ⟨d⟩ := held
  exact ⟨Derivation.equalityElimination θ (emb x) (emb y) e d⟩

theorem classMotiveStepRename (E : LogicLineages.ComputabilityKnowledge.GorbowPRProgram.Program 4)
    (ctx ty : OTerm α) (θ : Formula (α ⊕ Fin 1)) (step : ClassMotiveStep E B Γ ctx ty θ)
    {β : Type} (j : α → β) (Δ : List (Formula β)) (keep : ∀ φ ∈ Γ, φ.relabel j ∈ Δ) :
    ClassMotiveStep E B Δ (ctx.relabel j) (ty.relabel j) (motiveRename θ j) := by
  intro γ k Θ x y stay edge held
  have keeps (φ : Formula α) (h : φ ∈ Γ) : φ.relabel (k ∘ j) ∈ Θ := by
    simpa only [formulaRelabelComposition] using stay _ (keep φ h)
  rw [motiveRenameCompose] at held ⊢
  apply step γ (k ∘ j) Θ x y keeps _ held
  simpa only [Term.relabel_relabel] using edge

#print axioms motiveAtSubst
#print axioms classMotiveStepRename
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleClassMotiveSyntaxProofV1
