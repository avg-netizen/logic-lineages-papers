module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessOperatorTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessBodyEvaluationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessOperatorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveMonotonicityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveOccurrenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessBodyLiftProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1PositiveEvaluationTargetsV1 Paper16ID1PositiveOccurrenceTargetsV1
open Paper16ID1LeastnessSequentTargetsV1 Paper16ID1LeastnessOperatorTargetsV1
open Paper16ID1LeastnessBodyEvaluationProofV1 Paper16ID1LeastnessOperatorProofV1 Paper16ID1LeastnessContextProofV1
open Paper16ID1PositiveMonotonicityProofV1 Paper16ID1PositiveOccurrenceProofV1 Paper16ID1ControlledReductionSetupProofV1

theorem lifted_body (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (b : Ordinal.{0}) (v : α → Nat) (n : Nat) (Gamma : Set InfFormula)
    (counterexample : invariantCounterexample B theta v ∈ Gamma)
    (earlier : ∀ m : Nat, ControlledDerivation B baseOperator (leastnessRank B theta) (leastnessHeight B theta b)
      (insert (.member b m false) (insert (invariantAt theta v m) {invariantCounterexample B theta v}))) :
    ControlledDerivation B (stageOperator b) (leastnessRank B theta)
      (leastnessHeight B theta b + (positiveHeight (bodyWithParameters B α) : Ordinal.{0}))
      (insert (translate b ![n] B.formula Fin.elim0 false) (insert (replacedAt B theta v n) Gamma)) := by
  have atoms (m : Nat) : ControlledDerivation B (stageOperator b) (leastnessRank B theta) (leastnessHeight B theta b)
      (insert (dual (.member b m true)) (insert (invariantAt theta v m) Gamma)) := by
    apply controlled_weaken (stage_skolem b) (stage_enlarge b (earlier m))
    intro p member
    rcases member with same | same | same
    · exact Or.inl same
    · exact Or.inr (Or.inl same)
    · have equal : p = invariantCounterexample B theta v := same
      subst p
      exact Or.inr (Or.inr counterexample)
  have lifted := exact_ControlledPositiveMonotonicity B (stageOperator b) (stage_skolem b) (stage_arithmetic b)
    (leastnessRank B theta) (leastnessHeight B theta b) Gamma (fun m => .member b m true) (invariantAt theta v)
    (stage_height_member b B theta) (stage_atom_parameters b) (stage_invariant_parameters b theta v) atoms
    (α ⊕ Fin 1) (bodyWithParameters B α) (Sum.elim v ![n])
  simpa only [body_stage_negative, body_invariant] using lifted

theorem body_free (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (b : Ordinal.{0}) (v : α → Nat) (n : Nat) (free : positivePredicate (bodyWithParameters B α) = false) :
    translate b ![n] B.formula Fin.elim0 false = dual (replacedAt B theta v n) := by
  calc
    _ = dual (positiveValue (fun m => .member b m true) (Sum.elim v ![n]) (bodyWithParameters B α)) :=
      (body_stage_negative B α b v n).symm
    _ = dual (positiveValue (invariantAt theta v) (Sum.elim v ![n]) (bodyWithParameters B α)) :=
      congrArg dual (value_independent (bodyWithParameters B α) _ _ (Sum.elim v ![n]) free)
    _ = _ := by rw [body_invariant]

theorem free_body_step (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1))
    (b : Ordinal.{0}) (v : α → Nat) (n : Nat) (Gamma : Set InfFormula)
    (free : positivePredicate (bodyWithParameters B α) = false)
    (counterexample : invariantCounterexample B theta v ∈ Gamma) (positive : invariantAt theta v n ∈ Gamma)
    (negative : translate b ![n] B.formula Fin.elim0 false ∈ Gamma) :
    ControlledDerivation B baseOperator (leastnessRank B theta) (leastnessBaseHeight B theta + 2) Gamma := by
  apply counterexample_introduction B theta v n (leastnessRank B theta) Gamma counterexample positive
  rw [← body_free B theta b v n free]
  exact negative

#print axioms lifted_body
#print axioms body_free
#print axioms free_body_step

end LogicLineages.PersistentMarking.Paper16ID1LeastnessBodyLiftProofV1
