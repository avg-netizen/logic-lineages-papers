module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveEvaluationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveStageEvaluationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositivePredicateEvaluationProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticPredicateSubstitution SourceComputabilityFormulaSupportProof
open ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1PositiveEvaluationTargetsV1
open Paper16ID1PositiveStageEvaluationProofV1 Paper16ID1FiniteSyntaxProofV1

theorem lift_translation {α : Type} (theta : Formula (α ⊕ Fin 1))
    (a : Ordinal.{0}) (v : α → Nat) (m n : Nat) (sign : Bool) :
    translate a (Sum.elim (Sum.elim v ![m]) ![n]) (liftPredicateFormula theta) Fin.elim0 sign =
      translate a (Sum.elim v ![n]) theta Fin.elim0 sign := by
  unfold liftPredicateFormula
  rw [exact_FormulaTranslationRelabel]
  congr 1
  funext x
  cases x <;> rfl

theorem exact_PositivePredicateEvaluation : PositivePredicateEvaluation := by
  intro alpha B
  induction B with
  | arithmetic phi =>
    intro theta v
    exact arithmetic_translation phi largeStage 0 v true
  | predicate t =>
    intro theta v
    change translate largeStage v (instantiate theta (arithmeticEmbedding.onTerm t)) Fin.elim0 true = _
    rw [exact_InstantiateTranslation]
    rfl
  | conj p q ihp ihq =>
    intro theta v
    change translate largeStage v (substitutePredicate p theta ⊓ substitutePredicate q theta) Fin.elim0 true = _
    rw [translate_conjunction, ihp, ihq]
    rfl
  | guarded guard p ih =>
    intro theta v
    change InfFormula.disjunction (translate largeStage v (arithmeticEmbedding.onFormula guard) Fin.elim0 false)
      (translate largeStage v (substitutePredicate p theta) Fin.elim0 true) = _
    rw [arithmetic_translation guard largeStage 0 v false, ih]
    rfl
  | all p ih =>
    intro theta v
    change translate largeStage v (allOne (substitutePredicate p (liftPredicateFormula theta))) Fin.elim0 true =
      .universal (fun m => positiveValue
        (fun n => translate largeStage (Sum.elim v ![n]) theta Fin.elim0 true) (Sum.elim v ![m]) p)
    rw [exact_AllOneTranslation]
    simp only [if_true]
    congr 1
    funext m
    rw [ih]
    have same : (fun n => translate largeStage (Sum.elim (Sum.elim v ![m]) ![n])
        (liftPredicateFormula theta) Fin.elim0 true) =
        (fun n => translate largeStage (Sum.elim v ![n]) theta Fin.elim0 true) := by
      funext n
      exact lift_translation theta largeStage v m n true
    rw [same]

#print axioms lift_translation
#print axioms exact_PositivePredicateEvaluation

end LogicLineages.PersistentMarking.Paper16ID1PositivePredicateEvaluationProofV1
