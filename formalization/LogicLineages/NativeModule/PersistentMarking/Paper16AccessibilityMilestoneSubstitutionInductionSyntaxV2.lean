module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsBindingProof
import LogicLineages.NativeModule.PersistentMarking.ConditionalUpperUniformInstanceProof
import LogicLineages.PersistentMarking.NumberedWindowTypeApplicationRuleChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalComputabilityApplicationSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceIntroductionSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Syntax and logic support for the structural induction under computable substitution
(`Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2`; Fable C, 27 November 2026).

* substitution and renaming laws for the new formula families (`depthAt`, `instantiated`,
  `pushed`, `environment`), and for the invariant `claim` of the induction;
* instantiation of the universal blocks (`environmentApply`, `claimApply`);
* finite conjunctions (`conjunctionIntro`, `conjunctionElim`) and a few one-line rules of the
  calculus.

`claim … n` is the invariant: for every listed type `τ`, every address of depth below `n`
typed `τ`, every stack satisfying the environment condition and every instance of the address
by the stack, the instance is computable at `τ`. No arithmetic is proved here. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAccessibilityRules (carrier)
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalClosedProgramsBindingProof (introduction elimination)
open ID1Completion.InternalTagArithmeticSyntaxProof
  (emb suc z eqn sucSubst zSubst bindEmbedding varBind)
open ID1Completion.InternalRecursionClosureSyntaxProof (allBlockSubst liftedEmbedding conjunctionSubst)
open ID1Completion.InternalRecursionGraphSyntaxProof (witnessLift liftSubst)
open ID1Completion.InternalComputabilityApplicationSyntaxProof (programSubst numeralSubst)
open ID1Completion.InternalSourceIntroductionSyntaxProof (formulaRelabelAsSubst termRelabelAsSubst)
open ID1Completion.InternalAdditionLawsProof (impSubst)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.SourcePresentation (Data sourceBody)
open SourceComputabilityFormulaSupportProof (numeral)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts formula)
open NumberedWindowTypeApplicationRuleChecks (exact_FormulaSubstitution)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalProbeTargets (typedAt typeCode)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowOriginalComputabilityFormulaTargets (formulaType)
open ConditionalUpperUniformInstanceProof (carrierSubst)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2

/-! ### One-line rules of the calculus -/

section Logic
variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem hyp {f : Formula α} : Nonempty (Derivation body (f :: Γ) f) :=
  ⟨Derivation.hypothesis List.mem_cons_self⟩

theorem wk {g f : Formula α} (h : Nonempty (Derivation body Γ f)) :
    Nonempty (Derivation body (g :: Γ) f) :=
  h.map (Derivation.weakening (fun _ hp => List.mem_cons_of_mem _ hp))

theorem mp {f g : Formula α} (h : Nonempty (Derivation body Γ (f.imp g)))
    (a : Nonempty (Derivation body Γ f)) : Nonempty (Derivation body Γ g) := by
  obtain ⟨h⟩ := h
  obtain ⟨a⟩ := a
  exact ⟨Derivation.implicationElimination h a⟩

theorem impI {f g : Formula α} (h : Nonempty (Derivation body (f :: Γ) g)) :
    Nonempty (Derivation body Γ (f.imp g)) := by
  obtain ⟨h⟩ := h
  exact ⟨Derivation.implicationIntroduction h⟩

/-- Implication introduction, with the hypothesis handed to the continuation. -/
theorem impIntroWith {f g : Formula α}
    (k : Nonempty (Derivation body (f :: Γ) f) → Nonempty (Derivation body (f :: Γ) g)) :
    Nonempty (Derivation body Γ (f.imp g)) :=
  impI (k hyp)

theorem andL {f g : Formula α} (h : Nonempty (Derivation body Γ (f ⊓ g))) :
    Nonempty (Derivation body Γ f) := by
  obtain ⟨h⟩ := h
  exact ⟨Derivation.conjunctionLeft h⟩

theorem andR {f g : Formula α} (h : Nonempty (Derivation body Γ (f ⊓ g))) :
    Nonempty (Derivation body Γ g) := by
  obtain ⟨h⟩ := h
  exact ⟨Derivation.conjunctionRight h⟩

theorem andI {f g : Formula α} (a : Nonempty (Derivation body Γ f))
    (b : Nonempty (Derivation body Γ g)) : Nonempty (Derivation body Γ (f ⊓ g)) := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  exact ⟨Derivation.conjunctionIntroduction a b⟩

theorem exfalso {f : Formula α} (h : Nonempty (Derivation body Γ ⊥)) :
    Nonempty (Derivation body Γ f) := by
  obtain ⟨h⟩ := h
  exact ⟨Derivation.explosion h⟩

/-- A derivation moved under a block of fresh variables and one more hypothesis. -/
theorem liftInto {k : Nat} {f : Formula α} (g : Formula (α ⊕ Fin k))
    (h : Nonempty (Derivation body Γ f)) :
    Nonempty (Derivation body (g :: Γ.map (fun p => p.relabel Sum.inl)) (f.relabel Sum.inl)) :=
  renameInto h Sum.inl _ (fun p hp => List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

theorem conjunctionIntro (fs : List (Formula α))
    (h : ∀ f ∈ fs, Nonempty (Derivation body Γ f)) :
    Nonempty (Derivation body Γ (conjunctionOf fs)) := by
  induction fs with
  | nil => exact ⟨Derivation.implicationIntroduction (Derivation.hypothesis List.mem_cons_self)⟩
  | cons f fs ih =>
    obtain ⟨a⟩ := h f List.mem_cons_self
    obtain ⟨b⟩ := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    exact ⟨Derivation.conjunctionIntroduction a b⟩

theorem conjunctionElim (fs : List (Formula α))
    (h : Nonempty (Derivation body Γ (conjunctionOf fs))) (f : Formula α) (hf : f ∈ fs) :
    Nonempty (Derivation body Γ f) := by
  induction fs with
  | nil => cases hf
  | cons g fs ih =>
    obtain ⟨d⟩ := h
    have d' : Derivation body Γ (g ⊓ conjunctionOf fs) := d
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨Derivation.conjunctionLeft d'⟩
    · exact ih ⟨Derivation.conjunctionRight d'⟩ hf

end Logic

/-! ### Substitution and renaming -/

section Syntax
variable {α β : Type}

theorem unaryVecSubst (s : OTerm α) (f : α → OTerm β) :
    (fun i : Fin 1 => ((![s] : Fin 1 → OTerm α) i).subst f) = ![s.subst f] := by
  funext i
  exact Fin.cases rfl (fun a => Fin.elim0 a) i

theorem binaryVecSubst (s t : OTerm α) (f : α → OTerm β) :
    (fun i : Fin 2 => ((![s, t] : Fin 2 → OTerm α) i).subst f) = ![s.subst f, t.subst f] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun a => Fin.elim0 a)) i

theorem ternaryVecSubst (s t u : OTerm α) (f : α → OTerm β) :
    (fun i : Fin 3 => ((![s, t, u] : Fin 3 → OTerm α) i).subst f) =
      ![s.subst f, t.subst f, u.subst f] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun a => Fin.elim0 a))) i

theorem quaternaryVecSubst (s t u v : OTerm α) (f : α → OTerm β) :
    (fun i : Fin 4 => ((![s, t, u, v] : Fin 4 → OTerm α) i).subst f) =
      ![s.subst f, t.subst f, u.subst f, v.subst f] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun a => Fin.elim0 a)))) i

theorem depthAtSubst (P : StackPrograms) (n q : OTerm α) (ts : α → OTerm β) :
    (depthAt P n q).subst (fun a => emb (ts a)) = depthAt P (n.subst ts) (q.subst ts) := by
  simp only [depthAt, programSubst, binaryVecSubst, sucSubst, zSubst]

theorem instantiatedSubst (P : StackPrograms) (e q r : OTerm α) (ts : α → OTerm β) :
    (instantiated P e q r).subst (fun a => emb (ts a)) =
      instantiated P (e.subst ts) (q.subst ts) (r.subst ts) := by
  simp only [instantiated, programSubst, ternaryVecSubst, sucSubst, zSubst]

theorem pushedSubst (P : StackPrograms) (σ : LogicLineages.OrdinalComparison.Source.Ty)
    (u e s : OTerm α) (ts : α → OTerm β) :
    (pushed P σ u e s).subst (fun a => emb (ts a)) =
      pushed P σ (u.subst ts) (e.subst ts) (s.subst ts) := by
  simp only [pushed, programSubst, quaternaryVecSubst, sucSubst, zSubst, numeralSubst]

theorem atomSubst (test : Program 1) (x : OTerm α) (ts : α → OTerm β) :
    (atom test x).subst (fun a => emb (ts a)) = atom test (x.subst ts) := by
  simp only [atom, programSubst, unaryVecSubst, sucSubst, zSubst]

theorem typedSubst (h : Program 2) (τ : LogicLineages.OrdinalComparison.Source.Ty)
    (q : OTerm α) (ts : α → OTerm β) :
    (typedAt h τ q).subst (fun a => emb (ts a)) = typedAt h τ (q.subst ts) := by
  simp only [typedAt, programSubst, binaryVecSubst, numeralSubst]

theorem computableSubst (p : Program 3) (τ : LogicLineages.OrdinalComparison.Source.Ty)
    (x : OTerm α) (ts : α → OTerm β) :
    (formula p τ x).subst (fun a => emb (ts a)) = formula p τ (x.subst ts) :=
  exact_FormulaSubstitution p τ α β x ts

theorem conjunctionOfSubst (fs : List (Formula α)) (ts : α → ID1Completion.InternalCalculus.Term β) :
    (conjunctionOf fs).subst ts = conjunctionOf (fs.map fun f => f.subst ts) := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.subst ts ⊓ (conjunctionOf fs).subst ts =
      f.subst ts ⊓ conjunctionOf (fs.map fun f => f.subst ts)
    rw [ih]

theorem environmentAtSubst (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (σ : LogicLineages.OrdinalComparison.Source.Ty) (e : OTerm α)
    (ts : α → OTerm β) :
    (environmentAt data c p h P σ e).subst (fun a => emb (ts a)) =
      environmentAt data c p h P σ (e.subst ts) := by
  unfold environmentAt environmentMatrix
  rw [allBlockSubst, liftedEmbedding]
  simp only [impSubst, conjunctionSubst, carrierSubst, atomSubst, typedSubst, instantiatedSubst,
    computableSubst, liftSubst, FirstOrder.Language.Term.subst, Sum.elim_inr]

theorem environmentSubst (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty) (e : OTerm α)
    (ts : α → OTerm β) :
    (environment data c p h P types e).subst (fun a => emb (ts a)) =
      environment data c p h P types (e.subst ts) := by
  unfold environment
  rw [conjunctionOfSubst, List.map_map]
  congr 1
  apply List.map_congr_left
  intro σ _
  exact environmentAtSubst data c p h P σ e ts

/-- Matrix of the invariant at one type: address `q` (index 0), stack `e` (index 1), instance
`r` (index 2). -/
def claimMatrix (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) (n : OTerm α) : Formula (α ⊕ Fin 3) :=
  (depthAt P (n.relabel Sum.inl) (.var (.inr 0)) ⊓
    (carrier data false c (.var (.inr 0)) ⊓
      (typedAt h τ (.var (.inr 0)) ⊓
        (environment data c p h P types (.var (.inr 1)) ⊓
          instantiated P (.var (.inr 1)) (.var (.inr 0)) (.var (.inr 2)))))).imp
    (formula p τ (.var (.inr 2)))

/-- The invariant at one type. -/
def claimAt (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) (n : OTerm α) : Formula α :=
  allBlock (claimMatrix data c p h P types τ n)

/-- The invariant of the induction on the depth bound `n`. -/
def claim (data : Data) (c : Nat) (p : Program 3) (h : Program 2) (P : StackPrograms)
    (types : List LogicLineages.OrdinalComparison.Source.Ty) (n : OTerm α) : Formula α :=
  conjunctionOf (types.map fun τ => claimAt data c p h P types τ n)

theorem claimAtSubst (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) (n : OTerm α) (ts : α → OTerm β) :
    (claimAt data c p h P types τ n).subst (fun a => emb (ts a)) =
      claimAt data c p h P types τ (n.subst ts) := by
  unfold claimAt claimMatrix
  rw [allBlockSubst, liftedEmbedding]
  simp only [impSubst, conjunctionSubst, depthAtSubst, carrierSubst, typedSubst,
    environmentSubst, instantiatedSubst, computableSubst, liftSubst, FirstOrder.Language.Term.subst, Sum.elim_inr]

theorem claimSubst (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty) (n : OTerm α)
    (ts : α → OTerm β) :
    (claim data c p h P types n).subst (fun a => emb (ts a)) =
      claim data c p h P types (n.subst ts) := by
  unfold claim
  rw [conjunctionOfSubst, List.map_map]
  congr 1
  apply List.map_congr_left
  intro τ _
  exact claimAtSubst data c p h P types τ n ts

/-! Renaming, each from the substitution law. -/

theorem depthAtRename (P : StackPrograms) (n q : OTerm α) (j : α → β) :
    (depthAt P n q).relabel j = depthAt P (n.relabel j) (q.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (depthAt P n q).subst (fun a => emb (.var (j a))) = _
  rw [depthAtSubst, ← termRelabelAsSubst, ← termRelabelAsSubst]

theorem instantiatedRename (P : StackPrograms) (e q r : OTerm α) (j : α → β) :
    (instantiated P e q r).relabel j =
      instantiated P (e.relabel j) (q.relabel j) (r.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (instantiated P e q r).subst (fun a => emb (.var (j a))) = _
  rw [instantiatedSubst, ← termRelabelAsSubst, ← termRelabelAsSubst, ← termRelabelAsSubst]

theorem pushedRename (P : StackPrograms) (σ : LogicLineages.OrdinalComparison.Source.Ty)
    (u e s : OTerm α) (j : α → β) :
    (pushed P σ u e s).relabel j = pushed P σ (u.relabel j) (e.relabel j) (s.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (pushed P σ u e s).subst (fun a => emb (.var (j a))) = _
  rw [pushedSubst, ← termRelabelAsSubst, ← termRelabelAsSubst, ← termRelabelAsSubst]

theorem carrierRename (data : Data) (odd : Bool) (c : Nat) (x : OTerm α) (j : α → β) :
    (carrier data odd c x).relabel j = carrier data odd c (x.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (carrier data odd c x).subst (fun a => emb (.var (j a))) = _
  rw [carrierSubst, ← termRelabelAsSubst]

theorem typedRename (h : Program 2) (τ : LogicLineages.OrdinalComparison.Source.Ty)
    (q : OTerm α) (j : α → β) :
    (typedAt h τ q).relabel j = typedAt h τ (q.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (typedAt h τ q).subst (fun a => emb (.var (j a))) = _
  rw [typedSubst, ← termRelabelAsSubst]

theorem computableRename (p : Program 3) (τ : LogicLineages.OrdinalComparison.Source.Ty)
    (x : OTerm α) (j : α → β) :
    (formula p τ x).relabel j = formula p τ (x.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (formula p τ x).subst (fun a => emb (.var (j a))) = _
  rw [computableSubst, ← termRelabelAsSubst]

theorem atomRename' (test : Program 1) (x : OTerm α) (j : α → β) :
    (atom test x).relabel j = atom test (x.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (atom test x).subst (fun a => emb (.var (j a))) = _
  rw [atomSubst, ← termRelabelAsSubst]

theorem environmentRename (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty) (e : OTerm α)
    (j : α → β) :
    (environment data c p h P types e).relabel j =
      environment data c p h P types (e.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (environment data c p h P types e).subst (fun a => emb (.var (j a))) = _
  rw [environmentSubst, ← termRelabelAsSubst]

theorem claimRename (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty) (n : OTerm α)
    (j : α → β) :
    (claim data c p h P types n).relabel j = claim data c p h P types (n.relabel j) := by
  rw [formulaRelabelAsSubst]
  change (claim data c p h P types n).subst (fun a => emb (.var (j a))) = _
  rw [claimSubst, ← termRelabelAsSubst]

/-! Instantiation of the blocks. -/

theorem environmentWitness (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (σ : LogicLineages.OrdinalComparison.Source.Ty) (e b w : OTerm α) :
    (environmentMatrix data c p h P σ e).subst
        (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![b, w] i))) =
      (carrier data false c b ⊓ (atom P.bound b ⊓ (typedAt h σ b ⊓ instantiated P e b w))).imp
        (formula p σ w) := by
  have he : (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![b, w] i)) : α ⊕ Fin 2 → ID1Completion.InternalCalculus.Term α) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var ![b, w] a)) := by
    funext a
    cases a <;> rfl
  unfold environmentMatrix
  rw [he]
  simp only [impSubst, conjunctionSubst, carrierSubst, atomSubst, typedSubst, instantiatedSubst,
    computableSubst, witnessLift, FirstOrder.Language.Term.subst, Sum.elim_inr]
  rfl

theorem claimWitness (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) (n q e r : OTerm α) :
    (claimMatrix data c p h P types τ n).subst
        (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![q, e, r] i))) =
      (depthAt P n q ⊓ (carrier data false c q ⊓ (typedAt h τ q ⊓
        (environment data c p h P types e ⊓ instantiated P e q r)))).imp (formula p τ r) := by
  have he : (Sum.elim FirstOrder.Language.Term.var (fun i => emb (![q, e, r] i)) : α ⊕ Fin 3 → ID1Completion.InternalCalculus.Term α) =
      (fun a => emb (Sum.elim FirstOrder.Language.Term.var ![q, e, r] a)) := by
    funext a
    cases a <;> rfl
  unfold claimMatrix
  rw [he]
  simp only [impSubst, conjunctionSubst, depthAtSubst, carrierSubst, typedSubst,
    environmentSubst, instantiatedSubst, computableSubst, witnessLift, FirstOrder.Language.Term.subst, Sum.elim_inr]
  rfl

theorem computableInstance (p : Program 3) (τ : LogicLineages.OrdinalComparison.Source.Ty)
    (t : OTerm α) :
    instantiate (formula p τ (.var (.inr 0) : OTerm (α ⊕ Fin 1))) (emb t) = formula p τ t := by
  unfold instantiate
  rw [bindEmbedding, computableSubst, varBind]

end Syntax

/-! ### Uses of the blocks -/

section Use
variable {body : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- Computability moves along an equation. -/
theorem computableRewrite (p : Program 3) (τ : LogicLineages.OrdinalComparison.Source.Ty)
    {s t : OTerm α} (e : Nonempty (Derivation body Γ (eqn s t)))
    (h : Nonempty (Derivation body Γ (formula p τ s))) :
    Nonempty (Derivation body Γ (formula p τ t)) := by
  obtain ⟨e⟩ := e
  have h' : Nonempty (Derivation body Γ
      (instantiate (formula p τ (.var (.inr 0) : OTerm (α ⊕ Fin 1))) (emb s))) := by
    rw [computableInstance]
    exact h
  obtain ⟨h'⟩ := h'
  have r := Derivation.equalityElimination
    (formula p τ (.var (.inr 0) : OTerm (α ⊕ Fin 1))) (emb s) (emb t) e h'
  rw [computableInstance] at r
  exact ⟨r⟩

/-- An equation read backwards. -/
theorem eqnSymm {s t : OTerm α} (e : Nonempty (Derivation body Γ (eqn s t))) :
    Nonempty (Derivation body Γ (eqn t s)) := by
  obtain ⟨e⟩ := e
  exact ⟨ID1Completion.InternalTagArithmeticSupportProof.symm e⟩

/-- One instance of the environment condition. -/
theorem environmentApply (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (σ : LogicLineages.OrdinalComparison.Source.Ty) (hσ : σ ∈ types) (e b w : OTerm α)
    (env : Nonempty (Derivation body Γ (environment data c p h P types e)))
    (held : Nonempty (Derivation body Γ (carrier data false c b)))
    (isBound : Nonempty (Derivation body Γ (atom P.bound b)))
    (typed : Nonempty (Derivation body Γ (typedAt h σ b)))
    (inst : Nonempty (Derivation body Γ (instantiated P e b w))) :
    Nonempty (Derivation body Γ (formula p σ w)) := by
  have row : Nonempty (Derivation body Γ (environmentAt data c p h P σ e)) :=
    conjunctionElim _ env _ (List.mem_map.mpr ⟨σ, hσ, rfl⟩)
  have at' := elimination body α 2 Γ (environmentMatrix data c p h P σ e)
    (fun i => emb (![b, w] i)) row
  rw [environmentWitness] at at'
  exact mp at' (andI held (andI isBound (andI typed inst)))

/-- One instance of the invariant. -/
theorem claimApply (data : Data) (c : Nat) (p : Program 3) (h : Program 2)
    (P : StackPrograms) (types : List LogicLineages.OrdinalComparison.Source.Ty)
    (τ : LogicLineages.OrdinalComparison.Source.Ty) (hτ : τ ∈ types) (n q e r : OTerm α)
    (ih : Nonempty (Derivation body Γ (claim data c p h P types n)))
    (depth : Nonempty (Derivation body Γ (depthAt P n q)))
    (held : Nonempty (Derivation body Γ (carrier data false c q)))
    (typed : Nonempty (Derivation body Γ (typedAt h τ q)))
    (env : Nonempty (Derivation body Γ (environment data c p h P types e)))
    (inst : Nonempty (Derivation body Γ (instantiated P e q r))) :
    Nonempty (Derivation body Γ (formula p τ r)) := by
  have row : Nonempty (Derivation body Γ (claimAt data c p h P types τ n)) :=
    conjunctionElim _ ih _ (List.mem_map.mpr ⟨τ, hτ, rfl⟩)
  have at' := elimination body α 3 Γ (claimMatrix data c p h P types τ n)
    (fun i => emb (![q, e, r] i)) row
  rw [claimWitness] at at'
  exact mp at' (andI depth (andI held (andI typed (andI env inst))))

end Use

#print axioms claimSubst
#print axioms claimApply
#print axioms environmentApply

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
