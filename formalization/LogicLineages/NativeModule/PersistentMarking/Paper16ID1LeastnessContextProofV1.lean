module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveEnlargeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledTranslationIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessContextProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1TautologyHeightTargetsV1 Paper16ID1LeastnessSequentTargetsV1
open Paper16ID1UniformIdentityProofV1 Paper16ID1FiniteBoundsProofV1
open Paper16ID1PositiveControlProofV1 Paper16ID1PositiveEnlargeProofV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1ControlledReductionSetupProofV1
open Paper16ID1ControlledTranslationIdentityProofV1 Paper16ID1InfinitaryTranslationProofV1

theorem base_height_member (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1)) :
    leastnessBaseHeight B theta ∈ baseOperator ∅ :=
  max_height_member (tautology_height_base theta) (tautology_height_base (replacedBody B theta))

theorem base_height_below (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1)) :
    leastnessBaseHeight B theta < heightLimit :=
  max_lt (tautology_height_below theta) (tautology_height_below (replacedBody B theta))

theorem source_identity_at (B : Positive (Fin 1)) {α : Type} (phi : Formula α) (v : α → Nat)
    (rho eta : Ordinal.{0}) (height : eta ∈ baseOperator ∅) (below : tautologyHeight largeStage phi ≤ eta)
    (Gamma : Set InfFormula) (positive : translate largeStage v phi Fin.elim0 true ∈ Gamma)
    (negative : dual (translate largeStage v phi Fin.elim0 true) ∈ Gamma) :
    ControlledDerivation B baseOperator rho eta Gamma := by
  have same := exact_TranslationDual α 0 phi largeStage v Fin.elim0 true
  simp only [Bool.not_true] at same
  have neg : translate largeStage v phi Fin.elim0 false ∈ Gamma := by rw [same]; exact negative
  have derived := exact_ControlledTranslationIdentity B baseOperator base_skolem base_arithmetic
    largeStage α 0 phi v Fin.elim0 Gamma positive neg
  exact enlarge_height base_skolem height below (raise_cut_rank derived zero_le)

theorem counterexample_introduction (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (v : α → Nat) (n : Nat) (rho : Ordinal.{0}) (Gamma : Set InfFormula)
    (counterexample : invariantCounterexample B theta v ∈ Gamma)
    (positive : invariantAt theta v n ∈ Gamma) (negative : dual (replacedAt B theta v n) ∈ Gamma) :
    ControlledDerivation B baseOperator rho (leastnessBaseHeight B theta + 2) Gamma := by
  let d := leastnessBaseHeight B theta
  let p := replacedAt B theta v n
  let q := dual (invariantAt theta v n)
  have left : ControlledDerivation B baseOperator rho d (insert p Gamma) :=
    source_identity_at B (replacedBody B theta) (Sum.elim v ![n]) rho d (base_height_member B theta)
      (le_max_right _ _) _ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ negative)
  have right : ControlledDerivation B baseOperator rho d (insert q Gamma) :=
    source_identity_at B theta (Sum.elim v ![n]) rho d (base_height_member B theta)
      (le_max_left _ _) _ (Set.mem_insert_of_mem _ positive) (Set.mem_insert _ _)
  have pairProof := conjunction_at base_skolem (successor_member (base_height_member B theta))
    (Order.lt_add_one_iff.mpr le_rfl) (Order.lt_add_one_iff.mpr le_rfl) p q left right
  have twoMember : d + 2 ∈ baseOperator ∅ := by simpa using finite_member base_arithmetic (base_height_member B theta) 2
  refine .disjunction (beta := d + 1) (invariantCounterexample B theta v) (member_at twoMember _) counterexample rfl ⟨n⟩ ?_
    ((add_lt_add_iff_left d).mpr (one_lt_two : (1 : Ordinal.{0}) < 2)) pairProof
  have qClosed : parameters q ⊆ baseOperator ∅ := by
    rw [parameters_dual]
    exact translation_parameters_base theta (Sum.elim v ![n]) Fin.elim0 true
  exact (Set.union_subset (translation_parameters_base (replacedBody B theta) (Sum.elim v ![n]) Fin.elim0 true) qClosed).trans
    (base_skolem.monotone (Set.empty_subset _))

#print axioms counterexample_introduction

end LogicLineages.PersistentMarking.Paper16ID1LeastnessContextProofV1
