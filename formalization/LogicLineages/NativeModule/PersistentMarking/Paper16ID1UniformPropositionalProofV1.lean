module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1KeptInversionProofV1
import Mathlib.Tactic.Tauto

public section
namespace LogicLineages.PersistentMarking.Paper16ID1UniformPropositionalProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1FiniteBoundsProofV1 Paper16ID1UniformLogicalProofV1 Paper16ID1KeptInversionProofV1
open Ordinal

theorem uniform_reindex {ι κ : Type} {B : Positive (Fin 1)} {Gamma : ι → Set InfFormula}
    (derived : UniformDerivable B Gamma) (f : κ → ι) : UniformDerivable B (Gamma ∘ f) := by
  obtain ⟨k, height, below, member, proofs⟩ := derived
  exact ⟨k, height, below, member, fun i => proofs (f i)⟩

theorem uniform_true {ι : Type} (B : Positive (Fin 1)) (Gamma : ι → Set InfFormula) :
    UniformDerivable B (fun i => insert (.literal true) (Gamma i)) := by
  refine ⟨0, 0, natCast_lt_epsilon 0 (largeStage + 1), base_arithmetic.zero ∅, ?_⟩
  intro i
  exact .conjunction (.literal true) (base_arithmetic.zero _) (Set.mem_insert _ _) rfl
    (fun index => nomatch index) (fun index => nomatch index) (fun index => nomatch index)

theorem uniform_false_elimination {ι : Type} {B : Positive (Fin 1)}
    (Gamma : ι → Set InfFormula)
    (derived : UniformDerivable B (fun i => insert (.literal false) (Gamma i))) : UniformDerivable B Gamma := by
  exact uniform_cut Gamma (fun _ => .literal false) 1
    (fun _ => by simpa only [rank, Nat.cast_one] using (Order.lt_add_one_iff.mpr (zero_le : (0 : Ordinal.{0}) ≤ largeStage))) (fun _ => Set.empty_subset _) derived (uniform_true B Gamma)

theorem uniform_conjunctive_inversion {ι : Type} {B : Positive (Fin 1)}
    (Gamma : ι → Set InfFormula) (p : ι → InfFormula) (conj : ∀ i, conjunctive (p i) = true)
    (index : ∀ i, Index (p i)) (params : ∀ i, parameters (p i) ⊆ baseOperator ∅)
    (derived : UniformDerivable B (fun i => insert (p i) (Gamma i))) :
    UniformDerivable B (fun i => insert (child B (p i) (index i)) (Gamma i)) := by
  obtain ⟨k, height, below, member, proofs⟩ := derived
  exact ⟨k, height, below, member, fun i =>
    kept_inversion base_skolem (p i) (conj i) (index i) (params i) (proofs i)⟩

theorem uniform_disjunction_join {ι : Type} {B : Positive (Fin 1)}
    (Gamma : ι → Set InfFormula) (p q : ι → InfFormula) (s t : Nat)
    (rankP : ∀ i, rank (p i) < largeStage + (s : Ordinal.{0}))
    (rankQ : ∀ i, rank (q i) < largeStage + (t : Ordinal.{0}))
    (paramsP : ∀ i, parameters (p i) ⊆ baseOperator ∅)
    (paramsQ : ∀ i, parameters (q i) ⊆ baseOperator ∅)
    (identityP : UniformDerivable B (fun i => {p i, dual (p i)}))
    (identityQ : UniformDerivable B (fun i => {q i, dual (q i)}))
    (premise : UniformDerivable B (fun i => insert (p i) (insert (q i) (Gamma i)))) :
    UniformDerivable B (fun i => insert (.disjunction (p i) (q i)) (Gamma i)) := by
  let Delta := fun i => insert (.disjunction (p i) (q i)) (Gamma i)
  have leftIntroduction : UniformDerivable B (fun i => insert (dual (p i)) (Delta i)) := by
    have start : UniformDerivable B (fun i => insert (p i) (insert (dual (p i)) (Delta i))) :=
      uniform_weaken identityP (by
        intro i x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        tauto)
    have lifted := uniform_disjunction (fun i => insert (dual (p i)) (Delta i)) p q true paramsP start
    exact uniform_weaken lifted (by
      intro i x hx
      dsimp [Delta] at hx ⊢
      simp only [Set.mem_insert_iff] at hx ⊢
      tauto)
  have rightIntroduction : UniformDerivable B (fun i => insert (dual (q i)) (Delta i)) := by
    have start : UniformDerivable B (fun i => insert (q i) (insert (dual (q i)) (Delta i))) :=
      uniform_weaken identityQ (by
        intro i x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
        tauto)
    have lifted := uniform_disjunction (fun i => insert (dual (q i)) (Delta i)) p q false paramsQ start
    exact uniform_weaken lifted (by
      intro i x hx
      dsimp [Delta] at hx ⊢
      simp only [Set.mem_insert_iff] at hx ⊢
      tauto)
  have first : UniformDerivable B (fun i => insert (q i) (Delta i)) := by
    apply uniform_cut (fun i => insert (q i) (Delta i)) p s rankP paramsP
    · exact uniform_weaken premise (by
        intro i x hx
        dsimp [Delta] at hx ⊢
        simp only [Set.mem_insert_iff] at hx ⊢
        tauto)
    · exact uniform_weaken leftIntroduction (by
        intro i x hx
        simp only [Set.mem_insert_iff] at hx ⊢
        tauto)
  exact uniform_cut Delta q t rankQ paramsQ first rightIntroduction

#print axioms uniform_false_elimination
#print axioms uniform_conjunctive_inversion
#print axioms uniform_disjunction_join

end LogicLineages.PersistentMarking.Paper16ID1UniformPropositionalProofV1
