module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessOperatorTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessBodyLiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessBodyEvaluationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessOperatorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveOccurrenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import Lean.Elab.Tactic.Omega

public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessPredicateStepProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1PositiveEvaluationTargetsV1 Paper16ID1PositiveOccurrenceTargetsV1
open Paper16ID1LeastnessSequentTargetsV1 Paper16ID1LeastnessOperatorTargetsV1
open Paper16ID1LeastnessBodyLiftProofV1 Paper16ID1LeastnessBodyEvaluationProofV1 Paper16ID1LeastnessOperatorProofV1
open Paper16ID1LeastnessContextProofV1 Paper16ID1LeastnessHeightProofV1
open Paper16ID1PositiveOccurrenceProofV1 Paper16ID1PositiveControlProofV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1UniformIdentityProofV1

theorem predicate_body_step (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (b : Ordinal.{0}) (v : α → Nat) (n : Nat) (Gamma : Set InfFormula)
    (contains : positivePredicate (bodyWithParameters B α) = true)
    (counterexample : invariantCounterexample B theta v ∈ Gamma) (positive : invariantAt theta v n ∈ Gamma)
    (earlier : ∀ m : Nat, ControlledDerivation B baseOperator (leastnessRank B theta) (leastnessHeight B theta b)
      (insert (.member b m false) (insert (invariantAt theta v m) {invariantCounterexample B theta v}))) :
    ControlledDerivation B baseOperator (leastnessRank B theta)
      (leastnessHeight B theta b + ((positiveHeight (bodyWithParameters B α) + 3 : Nat) : Ordinal.{0}))
      (insert (translate b ![n] B.formula Fin.elim0 false) Gamma) := by
  let h := leastnessHeight B theta b
  let gap := positiveHeight (bodyWithParameters B α) + 3
  let Delta : Set InfFormula := insert (translate b ![n] B.formula Fin.elim0 false) Gamma
  have parameter : b ∈ parameters (translate b ![n] B.formula Fin.elim0 false) := by
    rw [← body_stage_negative B α b v n, parameters_dual, stage_parameters, contains]
    exact Set.mem_singleton b
  have left := swap (stage_skolem b) (lifted_body B theta b v n Gamma counterexample earlier)
  have right := counterexample_introduction B theta v n (leastnessRank B theta)
    (insert (dual (replacedAt B theta v n)) Delta)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ counterexample))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ positive)) (Set.mem_insert _ _)
  have heightMember : h + (gap : Ordinal.{0}) ∈ stageOperator b ∅ :=
    finite_member (stage_arithmetic b) (stage_height_member b B theta) gap
  have leftBelow : h + (positiveHeight (bodyWithParameters B α) : Ordinal.{0}) < h + (gap : Ordinal.{0}) :=
    finite_below h (by dsimp [gap]; omega)
  have rightBelow : leastnessBaseHeight B theta + 2 < h + (gap : Ordinal.{0}) := by
    have first : leastnessBaseHeight B theta + 2 < h := by simpa using base_finite_below B theta b 2
    have last : h ≤ h + (gap : Ordinal.{0}) := by
      simpa only [add_zero] using (add_le_add_iff_left h).mpr (zero_le : (0 : Ordinal.{0}) ≤ (gap : Ordinal.{0}))
    exact first.trans_le last
  have cutProof : ControlledDerivation B (stageOperator b) (leastnessRank B theta) (h + (gap : Ordinal.{0})) Delta :=
    .cut (replacedAt B theta v n) (global_member (stage_skolem b) heightMember _)
      (((translation_parameters_base (replacedBody B theta) (Sum.elim v ![n]) Fin.elim0 true).trans
        (stage_contains b ∅)).trans ((stage_skolem b).monotone (Set.empty_subset _)))
      (translation_cut_bound (replacedBody B theta) (Sum.elim v ![n]) Fin.elim0 true)
      leftBelow rightBelow left (stage_enlarge b right)
  exact stage_absorb b ⟨_, Set.mem_insert _ _, parameter⟩ cutProof

#print axioms predicate_body_step

end LogicLineages.PersistentMarking.Paper16ID1LeastnessPredicateStepProofV1
