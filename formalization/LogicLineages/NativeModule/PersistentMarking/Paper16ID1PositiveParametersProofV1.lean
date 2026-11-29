module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveMonotonicityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ArithmeticTruthProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveParametersProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1PositiveEvaluationTargetsV1
open Paper16ID1ArithmeticTruthProofV1 Paper16ID1TranslationShapeProofV1

theorem arithmetic_parameters {α : Type}
    (phi : LogicLineages.OrdinalComparison.TerminationOrdering.OrdinaryArithmetic.Formula α)
    (v : α → Nat) (sign : Bool) : parameters (translate 0 v (arithmeticEmbedding.onFormula phi) Fin.elim0 sign) = ∅ := by
  have free : Paper16ID1TranslationShapeTargetsV1.hasPredicate (arithmeticEmbedding.onFormula phi) = false := arithmetic_hasPredicate phi
  rw [exact_TranslationParameters, free]
  rfl

theorem positive_parameters {H : OrdinalOperator} (P : Nat → InfFormula)
    (closed : ∀ n, parameters (P n) ⊆ H ∅) {α : Type} (C : Positive α) :
    ∀ v : α → Nat, parameters (positiveValue P v C) ⊆ H ∅ := by
  induction C with
  | arithmetic phi => intro v; rw [positiveValue, arithmetic_parameters]; exact Set.empty_subset _
  | predicate t => intro v; exact closed _
  | conj p q ihp ihq =>
    intro v
    change (parameters (positiveValue P v p) ∪ (parameters (positiveValue P v q) ∪ ∅)) ∪ ∅ ⊆ H ∅
    simp only [Set.union_empty]
    exact Set.union_subset (ihp v) (ihq v)
  | guarded guard p ih =>
    intro v
    change parameters (translate 0 v (arithmeticEmbedding.onFormula guard) Fin.elim0 false) ∪ _ ⊆ _
    rw [arithmetic_parameters, Set.empty_union]
    exact ih v
  | all p ih =>
    intro v a member
    obtain ⟨n, member⟩ := member
    exact ih (Sum.elim v ![n]) member

#print axioms positive_parameters

end LogicLineages.PersistentMarking.Paper16ID1PositiveParametersProofV1
