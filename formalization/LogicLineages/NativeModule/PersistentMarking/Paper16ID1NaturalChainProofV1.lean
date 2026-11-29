module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NaturalChainTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NaturalChainStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledStructuralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1
import Lean.Elab.Tactic.Omega

public section
namespace LogicLineages.PersistentMarking.Paper16ID1NaturalChainProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1InfinitaryRankTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1NaturalChainTargetsV1 Paper16ID1TautologyHeightTargetsV1
open Paper16ID1NaturalChainStepProofV1 Paper16ID1UniformIdentityProofV1 Paper16ID1FiniteBoundsProofV1
open Paper16ID1ControlledReductionSetupProofV1 Paper16ID1ControlledStructuralProofV1 Paper16ID1TautologyHeightProofV1
open Ordinal
open scoped Ordinal

theorem exact_NaturalChain : NaturalChain := by
  intro B alpha theta v n
  let d := tautologyHeight largeStage theta
  induction n with
  | zero =>
    simpa only [Nat.mul_zero, Nat.cast_zero, add_zero] using
      chain_identity B theta v 0 _ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  | succ n ih =>
    let Delta : Set InfFormula := insert (instanceFormula theta v (n + 1) true)
      {instanceFormula theta v 0 false, counterexample theta v}
    have heightMember : d + ((3 * (n + 1) : Nat) : Ordinal.{0}) ∈ baseOperator ∅ :=
      base_arithmetic.add ∅ d (tautology_height_base theta) _ (natural_member base_arithmetic ∅ (3 * (n + 1)))
    have leftBelow : d + ((3 * n : Nat) : Ordinal.{0}) < d + ((3 * (n + 1) : Nat) : Ordinal.{0}) := by
      apply (add_lt_add_iff_left d).mpr
      exact_mod_cast (show 3 * n < 3 * (n + 1) by omega)
    have rightBelow : d + 2 < d + ((3 * (n + 1) : Nat) : Ordinal.{0}) := by
      apply (add_lt_add_iff_left d).mpr
      exact_mod_cast (show 2 < 3 * (n + 1) by omega)
    have rightProof := counterexample_introduction B theta v n
      (insert (instanceFormula theta v n false) Delta) (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by
        dsimp [Delta]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto)
    have same : instanceFormula theta v n false = dual (instanceFormula theta v n true) := by
      simpa only [instanceFormula, Bool.not_true] using
        Paper16ID1InfinitaryTranslationProofV1.exact_TranslationDual (alpha ⊕ Fin 1) 0 theta largeStage (Sum.elim v ![n]) Fin.elim0 true
    rw [same] at rightProof
    exact .cut (instanceFormula theta v n true) (member_at heightMember _)
      ((translation_parameters_base theta (Sum.elim v ![n]) Fin.elim0 true).trans
        (base_skolem.monotone (Set.empty_subset _)))
      (translation_cut_bound theta (Sum.elim v ![n]) Fin.elim0 true) leftBelow rightBelow
      (controlled_weaken base_skolem ih (Set.insert_subset_insert (Set.subset_insert _ _))) rightProof

theorem exact_NaturalChainUniform : NaturalChainUniform := by
  intro B alpha theta
  let d := tautologyHeight largeStage theta
  have omegaMember : ω ∈ baseOperator ∅ := by
    simpa only [opow_one] using base_arithmetic.omegaPower ∅ 1
      (by simpa only [Nat.cast_one] using natural_member base_arithmetic ∅ 1)
  have heightMember : d + ω ∈ baseOperator ∅ :=
    base_arithmetic.add ∅ d (tautology_height_base theta) ω omegaMember
  have principal : IsPrincipal (· + ·) heightLimit := by
    change IsPrincipal (· + ·) (epsilon (largeStage + 1))
    simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow (epsilon (largeStage + 1))
  refine ⟨formulaSize theta + 1, d + ω,
    principal (tautology_height_below theta) (omega0_lt_epsilon _), heightMember, ?_⟩
  rintro ⟨v, n⟩
  have derived := exact_NaturalChain B alpha theta v n
  exact exact_ControlledStructural B baseOperator baseOperator base_skolem (fun _ => Set.Subset.rfl)
    _ _ _ (d + ω) _ _ derived le_rfl
    (((add_lt_add_iff_left d).mpr (natCast_lt_omega0 (3 * n))).le) Set.Subset.rfl (member_at heightMember _)

#print axioms exact_NaturalChain
#print axioms exact_NaturalChainUniform

end LogicLineages.PersistentMarking.Paper16ID1NaturalChainProofV1
