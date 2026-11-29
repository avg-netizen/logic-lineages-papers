module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveStageEvaluationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositivePredicateEvaluationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveRelabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessBodyEvaluationProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticPredicateSubstitution ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1PositiveEvaluationTargetsV1 Paper16ID1LeastnessSequentTargetsV1
open Paper16ID1PositiveStageEvaluationProofV1 Paper16ID1PositivePredicateEvaluationProofV1
open Paper16ID1PositiveRelabelProofV1 Paper16ID1InfinitaryTranslationProofV1

theorem body_stage (B : Positive (Fin 1)) (α : Type) (a : Ordinal.{0}) (v : α → Nat) (n : Nat) :
    positiveValue (fun m => .member a m true) (Sum.elim v ![n]) (bodyWithParameters B α) =
      translate a ![n] B.formula Fin.elim0 true := by
  rw [exact_PositiveStageEvaluation]
  exact exact_PositiveTranslationRelabel (Fin 1) (α ⊕ Fin 1) B Sum.inr a (Sum.elim v ![n]) true

theorem body_stage_negative (B : Positive (Fin 1)) (α : Type) (a : Ordinal.{0}) (v : α → Nat) (n : Nat) :
    dual (positiveValue (fun m => .member a m true) (Sum.elim v ![n]) (bodyWithParameters B α)) =
      translate a ![n] B.formula Fin.elim0 false := by
  rw [body_stage]
  simpa only [Bool.not_true] using (exact_TranslationDual (Fin 1) 0 B.formula a ![n] Fin.elim0 true).symm

theorem body_invariant (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) (n : Nat) :
    positiveValue (invariantAt theta v) (Sum.elim v ![n]) (bodyWithParameters B α) = replacedAt B theta v n := by
  have evaluated := exact_PositivePredicateEvaluation (α ⊕ Fin 1) (bodyWithParameters B α)
    (liftPredicateFormula theta) (Sum.elim v ![n])
  have same : (fun m => translate largeStage (Sum.elim (Sum.elim v ![n]) ![m])
      (liftPredicateFormula theta) Fin.elim0 true) = invariantAt theta v := by
    funext m
    exact lift_translation theta largeStage v n m true
  rw [same] at evaluated
  exact evaluated.symm

#print axioms body_stage
#print axioms body_stage_negative
#print axioms body_invariant

end LogicLineages.PersistentMarking.Paper16ID1LeastnessBodyEvaluationProofV1
