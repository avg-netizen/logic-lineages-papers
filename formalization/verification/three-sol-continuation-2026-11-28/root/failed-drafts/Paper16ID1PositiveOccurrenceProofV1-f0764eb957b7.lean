module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveOccurrenceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveParametersProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveOccurrenceProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1PositiveEvaluationTargetsV1 Paper16ID1PositiveOccurrenceTargetsV1 Paper16ID1PositiveParametersProofV1

theorem value_independent {α : Type} (C : Positive α) :
    ∀ (P Q : Nat → InfFormula) (v : α → Nat), positivePredicate C = false → positiveValue P v C = positiveValue Q v C := by
  induction C with
  | arithmetic phi => intro P Q v free; rfl
  | predicate t => intro P Q v free; cases free
  | conj p q ihp ihq =>
    intro P Q v free
    have parts : positivePredicate p = false ∧ positivePredicate q = false := by
      simpa only [positivePredicate, Bool.or_eq_false_iff] using free
    exact congrArg₂ encodedConjunction (ihp P Q v parts.1) (ihq P Q v parts.2)
  | guarded guard p ih => intro P Q v free; exact congrArg (InfFormula.disjunction _) (ih P Q v free)
  | all p ih =>
    intro P Q v free
    change InfFormula.universal (fun n => positiveValue P (Sum.elim v ![n]) p) = _
    congr 1
    funext n
    exact ih P Q (Sum.elim v ![n]) free

theorem stage_parameters {α : Type} (C : Positive α) : ∀ (a : Ordinal.{0}) (v : α → Nat),
    parameters (positiveValue (fun n => .member a n true) v C) = if positivePredicate C then {a} else ∅ := by
  induction C with
  | arithmetic phi => intro a v; exact arithmetic_parameters phi v true
  | predicate t => intro a v; rfl
  | conj p q ihp ihq =>
    intro a v
    change (parameters (positiveValue _ v p) ∪ (parameters (positiveValue _ v q) ∪ ∅)) ∪ ∅ = _
    rw [ihp, ihq]
    cases hp : positivePredicate p <;> cases hq : positivePredicate q <;>
      simp only [positivePredicate, hp, hq, Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true,
        Set.union_empty, Set.empty_union, Set.union_self]
  | guarded guard p ih =>
    intro a v
    change parameters (Paper16ID1InfinitaryTranslationTargetsV1.translate 0 v
      (arithmeticEmbedding.onFormula guard) Fin.elim0 false) ∪ _ = _
    rw [arithmetic_parameters, Set.empty_union, ih]
    rfl
  | all p ih =>
    intro a v
    change {x | ∃ n, x ∈ parameters (positiveValue _ (Sum.elim v ![n]) p)} = _
    simp_rw [ih]
    cases free : positivePredicate p
    · change {x | ∃ n : Nat, x ∈ if positivePredicate p then {a} else ∅} = if positivePredicate p then {a} else ∅
      simp only [free, Bool.false_eq_true, if_false]
      ext x
      constructor
      · rintro ⟨n, member⟩; cases member
      · intro member; cases member
    · change {x | ∃ n : Nat, x ∈ if positivePredicate p then {a} else ∅} = if positivePredicate p then {a} else ∅
      simp only [free, if_true]
      ext x
      constructor
      · rintro ⟨n, member⟩; exact member
      · intro member; exact ⟨0, member⟩

#print axioms value_independent
#print axioms stage_parameters

end LogicLineages.PersistentMarking.Paper16ID1PositiveOccurrenceProofV1
