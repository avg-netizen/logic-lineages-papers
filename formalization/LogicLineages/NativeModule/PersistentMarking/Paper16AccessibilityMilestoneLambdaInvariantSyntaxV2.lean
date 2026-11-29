module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSliceInductionDefinitions
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSliceInductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAccessibilityRulesSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.NativeModule.PersistentMarking.ConditionalUpperUniformInstanceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! Syntax support for the lambda fact with an object instance premise
(`Paper16AccessibilityMilestoneLambdaInvariantTargetsV2`; Fable C, 28 November 2026):
substitution, renaming and instantiation laws for `betaTarget`, `instancesFormula`, the
invariant `psi` of the slice induction and its descent formula `descend`; the shape of the
slice-induction premise at `psi` (`psiShape`); disjunction elimination. No arithmetic. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier edge membership)
open ID1Completion.InternalAccessibilityRulesSyntaxProof (edgeSubst)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalSliceInduction (sliceBody)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb suc z eqn sucSubst zSubst bindEmbedding varBind liftBind)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalComputabilityApplicationSyntaxProof
  (programSubst allEmbeddedSubst liftTermSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.SourcePresentation (Data sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open NumberedWindowInternalAtomicRefinement (freeSource)
open NumberedWindowInternalProbeTargets (typedAt)
open ConditionalUpperUniformInstanceProof (carrierSubst)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2

section Syntax
variable {α β : Type}

theorem notSubst (f : Formula α) (ts : α → ID1Completion.InternalCalculus.Term β) :
    (f.not).subst ts = (f.subst ts).not := rfl

theorem betaTargetSubst (bt : Program 3) (x u w : OTerm α) (ts : α → OTerm β) :
    (betaTarget bt x u w).subst (fun a => emb (ts a)) =
      betaTarget bt (x.subst ts) (u.subst ts) (w.subst ts) := by
  simp only [betaTarget, programSubst, ternaryVecSubst, sucSubst, zSubst]

theorem betaTargetRename (bt : Program 3) (x u w : OTerm α) (j : α → β) :
    (betaTarget bt x u w).relabel j =
      betaTarget bt (x.relabel j) (u.relabel j) (w.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (betaTarget bt x u w).subst (fun a => emb (.var (j a))) = _
  rw [betaTargetSubst, ← termRelabelAsSubst, ← termRelabelAsSubst, ← termRelabelAsSubst]

theorem edgeRename' (data : Data) (odd : Bool) (c : Nat) (x y : OTerm α) (j : α → β) :
    (edge data odd c x y).relabel j = edge data odd c (x.relabel j) (y.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (edge data odd c x y).subst (fun a => emb (.var (j a))) = _
  rw [edgeSubst, ← termRelabelAsSubst, ← termRelabelAsSubst]

theorem instancesSubst (p bt : Program 3) (σ τ : LogicLineages.OrdinalComparison.Source.Ty)
    (x : OTerm α) (ts : α → OTerm β) :
    (instancesFormula p bt σ τ x).subst (fun a => emb (ts a)) =
      instancesFormula p bt σ τ (x.subst ts) := by
  unfold instancesFormula instancesMatrix
  rw [allBlockSubst, liftedEmbedding]
  simp only [impSubst, conjunctionSubst, betaTargetSubst, computableSubst, liftSubst,
    FirstOrder.Language.Term.subst, Sum.elim_inr]

theorem instancesRename (p bt : Program 3) (σ τ : LogicLineages.OrdinalComparison.Source.Ty)
    (x : OTerm α) (j : α → β) :
    (instancesFormula p bt σ τ x).relabel j = instancesFormula p bt σ τ (x.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (instancesFormula p bt σ τ x).subst (fun a => emb (.var (j a))) = _
  rw [instancesSubst, ← termRelabelAsSubst]

theorem instancesWitness (p bt : Program 3) (σ τ : LogicLineages.OrdinalComparison.Source.Ty)
    (x u w : OTerm α) :
    (instancesMatrix p bt σ τ x).subst
        (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![u, w] i))) =
      (formula p σ u ⊓ betaTarget bt x u w).imp (formula p τ w) := by
  have he : (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![u, w] i)) :
      α ⊕ Fin 2 → ID1Completion.InternalCalculus.Term α) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var ![u, w] a)) := by
    funext a
    cases a <;> rfl
  unfold instancesMatrix
  rw [he]
  simp only [impSubst, conjunctionSubst, betaTargetSubst, computableSubst, witnessLift,
    FirstOrder.Language.Term.subst, Sum.elim_inr]
  rfl

/-- Matrix of the invariant of the slice induction on the instance `w`: lambda address `x`
(index 0), variable `u` (index 1). -/
def psiMatrix (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (w : OTerm α) : Formula (α ⊕ Fin 2) :=
  (carrier data false c (.var (.inr 0)) ⊓
    (typedAt h (.arrow σ τ) (.var (.inr 0)) ⊓
      ((atom neutralSource (.var (.inr 0))).not ⊓
        (carrier data false c (.var (.inr 1)) ⊓
          (atom freeSource (.var (.inr 1)) ⊓
            (betaTarget bt (.var (.inr 0)) (.var (.inr 1)) (w.relabel Sum.inl) ⊓
              instancesFormula p bt σ τ (.var (.inr 0)))))))).imp
    (formula p (.arrow σ τ) (.var (.inr 0)))

/-- The invariant: every typed non-neutral carrier whose beta target at some free variable is
`w` and whose instances are computable is computable at the arrow type. -/
def psi (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (w : OTerm α) : Formula α :=
  allBlock (psiMatrix data c p h bt σ τ w)

theorem psiSubst (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (w : OTerm α) (ts : α → OTerm β) :
    (psi data c p h bt σ τ w).subst (fun a => emb (ts a)) =
      psi data c p h bt σ τ (w.subst ts) := by
  unfold psi psiMatrix
  rw [allBlockSubst, liftedEmbedding]
  simp only [impSubst, conjunctionSubst, notSubst, carrierSubst, atomSubst, typedSubst,
    betaTargetSubst, instancesSubst, computableSubst, liftSubst,
    FirstOrder.Language.Term.subst, Sum.elim_inr]

theorem psiRename (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (w : OTerm α) (j : α → β) :
    (psi data c p h bt σ τ w).relabel j = psi data c p h bt σ τ (w.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (psi data c p h bt σ τ w).subst (fun a => emb (.var (j a))) = _
  rw [psiSubst, ← termRelabelAsSubst]

theorem psiWitness (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (w x u : OTerm α) :
    (psiMatrix data c p h bt σ τ w).subst
        (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![x, u] i))) =
      (carrier data false c x ⊓ (typedAt h (.arrow σ τ) x ⊓ ((atom neutralSource x).not ⊓
        (carrier data false c u ⊓ (atom freeSource u ⊓ (betaTarget bt x u w ⊓
          instancesFormula p bt σ τ x)))))).imp (formula p (.arrow σ τ) x) := by
  have he : (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![x, u] i)) :
      α ⊕ Fin 2 → ID1Completion.InternalCalculus.Term α) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var ![x, u] a)) := by
    funext a
    cases a <;> rfl
  unfold psiMatrix
  rw [he]
  simp only [impSubst, conjunctionSubst, notSubst, carrierSubst, atomSubst, typedSubst,
    betaTargetSubst, instancesSubst, computableSubst, witnessLift,
    FirstOrder.Language.Term.subst, Sum.elim_inr]
  rfl

theorem psiInstance (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (t : OTerm α) :
    instantiate (psi data c p h bt σ τ (.var (.inr 0) : OTerm (α ⊕ Fin 1))) (emb t) =
      psi data c p h bt σ τ t := by
  unfold instantiate
  rw [bindEmbedding, psiSubst, varBind]

/-- The induction hypothesis of the slice induction: the invariant at every positive-path
descendant. -/
def descend (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (w : OTerm α) : Formula α :=
  allOne ((edge data false c (w.relabel Sum.inl) (.var (.inr 0))).imp
    (psi data c p h bt σ τ (.var (.inr 0))))

theorem descendSubst (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (w : OTerm α) (ts : α → OTerm β) :
    (descend data c p h bt σ τ w).subst (fun a => emb (ts a)) =
      descend data c p h bt σ τ (w.subst ts) := by
  simp only [descend, allEmbeddedSubst, impSubst, edgeSubst, psiSubst, liftTermSubst]
  rfl

theorem descendRename (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (w : OTerm α) (j : α → β) :
    (descend data c p h bt σ τ w).relabel j = descend data c p h bt σ τ (w.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (descend data c p h bt σ τ w).subst (fun a => emb (.var (j a))) = _
  rw [descendSubst, ← termRelabelAsSubst]

/-- The premise of slice induction at the invariant is the carrier together with the descent
formula. -/
theorem psiShape (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) :
    replacedBody (sliceBody data c false)
        (psi data c p h bt σ τ (.var (.inr 0) : OTerm (α ⊕ Fin 1))) =
      carrier data false c (.var (.inr 0) : OTerm (α ⊕ Fin 1)) ⊓
        descend data c p h bt σ τ (.var (.inr 0) : OTerm (α ⊕ Fin 1)) := by
  rw [ID1Completion.InternalSliceInductionSyntaxProof.sliceReplacement]
  unfold PositiveArithmeticPredicateSubstitution.liftPredicateFormula
  rw [psiRename]
  rfl

end Syntax

section Use
variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- Elimination of the object disjunction. -/
theorem orElim {f g goal : Formula α} (h : Nonempty (Derivation body Γ (f ⊔ g)))
    (left : Nonempty (Derivation body (f :: Γ) goal))
    (right : Nonempty (Derivation body (g :: Γ) goal)) :
    Nonempty (Derivation body Γ goal) := by
  obtain ⟨h⟩ := h
  obtain ⟨left⟩ := left
  obtain ⟨right⟩ := right
  exact ⟨ID1Completion.InternalBetaTotalityProof.disjunctionElimination h
    (Derivation.implicationIntroduction left) (Derivation.implicationIntroduction right)⟩

/-- One instance of the object instance premise. -/
theorem instancesApply (p bt : Program 3) (σ τ : LogicLineages.OrdinalComparison.Source.Ty)
    (x u w : OTerm α)
    (all : Nonempty (Derivation body Γ (instancesFormula p bt σ τ x)))
    (arg : Nonempty (Derivation body Γ (formula p σ u)))
    (target : Nonempty (Derivation body Γ (betaTarget bt x u w))) :
    Nonempty (Derivation body Γ (formula p τ w)) := by
  have at' := elimination body α 2 Γ (instancesMatrix p bt σ τ x)
    (fun i => emb (![u, w] i)) all
  rw [instancesWitness] at at'
  exact mp at' (andI arg target)

/-- One instance of the invariant. -/
theorem psiApply (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (w x u : OTerm α)
    (all : Nonempty (Derivation body Γ (psi data c p h bt σ τ w)))
    (held : Nonempty (Derivation body Γ (carrier data false c x)))
    (typed : Nonempty (Derivation body Γ (typedAt h (.arrow σ τ) x)))
    (shape : Nonempty (Derivation body Γ (atom neutralSource x).not))
    (heldU : Nonempty (Derivation body Γ (carrier data false c u)))
    (free : Nonempty (Derivation body Γ (atom freeSource u)))
    (target : Nonempty (Derivation body Γ (betaTarget bt x u w)))
    (instances : Nonempty (Derivation body Γ (instancesFormula p bt σ τ x))) :
    Nonempty (Derivation body Γ (formula p (.arrow σ τ) x)) := by
  have at' := elimination body α 2 Γ (psiMatrix data c p h bt σ τ w)
    (fun i => emb (![x, u] i)) all
  rw [psiWitness] at at'
  exact mp at' (andI held (andI typed (andI shape (andI heldU (andI free
    (andI target instances))))))

/-- The descent formula at one descendant. -/
theorem descendApply (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (bt : Program 3)
    (σ τ : LogicLineages.OrdinalComparison.Source.Ty) (w t : OTerm α)
    (all : Nonempty (Derivation body Γ (descend data c p h bt σ τ w)))
    (step : Nonempty (Derivation body Γ (edge data false c w t))) :
    Nonempty (Derivation body Γ (psi data c p h bt σ τ t)) := by
  obtain ⟨proof⟩ := all
  obtain ⟨e⟩ := step
  rw [descend] at proof
  have inst := Derivation.universalElimination (emb t) proof
  simp only [instantiate, bindEmbedding, impSubst, edgeSubst, psiSubst, liftBind, varBind]
    at inst
  exact ⟨Derivation.implicationElimination inst e⟩

end Use

#print axioms psiShape
#print axioms psiApply
#print axioms descendApply

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantSyntaxV2
