module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessPredicateStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessBodyLiftProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessStageProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1PositiveEvaluationTargetsV1 Paper16ID1PositiveOccurrenceTargetsV1 Paper16ID1LeastnessSequentTargetsV1
open Paper16ID1LeastnessPredicateStepProofV1 Paper16ID1LeastnessBodyLiftProofV1
open Paper16ID1LeastnessHeightProofV1 Paper16ID1LeastnessContextProofV1 Paper16ID1FiniteBoundsProofV1

theorem leastness_stage_all (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (a : Ordinal.{0}) (v : α → Nat) (n : Nat) :
    ControlledDerivation B baseOperator (leastnessRank B theta) (leastnessHeight B theta a)
      (insert (.member a n false) (insert (invariantAt theta v n) {invariantCounterexample B theta v})) := by
  refine Ordinal.lt_wf.induction (C := fun a => ∀ (v : α → Nat) (n : Nat),
    ControlledDerivation B baseOperator (leastnessRank B theta) (leastnessHeight B theta a)
      (insert (.member a n false) (insert (invariantAt theta v n) {invariantCounterexample B theta v}))) a ?_ v n
  intro a earlier v n
  let Gamma : Set InfFormula := insert (.member a n false) (insert (invariantAt theta v n) {invariantCounterexample B theta v})
  have parameter : a ∈ baseOperator (sequentParameters Gamma) :=
    base_skolem.extensive _ ⟨.member a n false, Set.mem_insert _ _, Set.mem_singleton a⟩
  have heightMember : leastnessHeight B theta a ∈ baseOperator (sequentParameters Gamma) :=
    height_in_hull base_arithmetic _ B theta a (member_at (base_height_member B theta) Gamma) parameter
  have counterexample : invariantCounterexample B theta v ∈ Gamma :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have positive : invariantAt theta v n ∈ Gamma := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  by_cases contains : positivePredicate (bodyWithParameters B α) = true
  · refine .conjunction (.member a n false) heightMember (Set.mem_insert _ _) rfl
      (fun b => leastnessHeight B theta b.val + ((positiveHeight (bodyWithParameters B α) + 3 : Nat) : Ordinal.{0}))
      (fun b => height_step B theta a b.val _ b.property) ?_
    intro b
    exact predicate_body_step B theta b.val v n Gamma contains counterexample positive
      (fun m => earlier b.val b.property v m)
  · have free : positivePredicate (bodyWithParameters B α) = false := Bool.eq_false_iff.mpr contains
    refine .conjunction (.member a n false) heightMember (Set.mem_insert _ _) rfl
      (fun _ => leastnessBaseHeight B theta + 2) (fun _ => by simpa using base_finite_below B theta a 2) ?_
    intro b
    exact free_body_step B theta b.val v n _ free (Set.mem_insert_of_mem _ counterexample)
      (Set.mem_insert_of_mem _ positive) (Set.mem_insert _ _)

theorem exact_LeastnessStageSequent : LeastnessStageSequent := by
  intro B alpha theta a bound v n
  exact leastness_stage_all B theta a v n

#print axioms leastness_stage_all
#print axioms exact_LeastnessStageSequent

end LogicLineages.PersistentMarking.Paper16ID1LeastnessStageProofV1
