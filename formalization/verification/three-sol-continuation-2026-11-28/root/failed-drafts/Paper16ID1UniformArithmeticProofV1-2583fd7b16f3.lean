module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ArithmeticTruthProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersBHProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalCalculusSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16ID1UniformArithmeticProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalCalculusSupportProof
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1InfinitaryRankTargetsV1 Paper16ID1TranslationShapeTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1FiniteBoundsProofV1 Paper16ID1ArithmeticTruthProofV1
open Paper16ID1InfinitaryTranslationProofV1 Paper16ID1TautologyHeightProofV1 Paper16PohlersBHProofV2

theorem uniform_predicate_free_formula (B : Positive (Fin 1)) {α : Type}
    (phi : language.Formula α) (free : hasPredicate phi = false)
    (valid : ∀ v : α → Nat, realize (belowStage B largeStage) phi v) :
    UniformDerivable B (fun v : α → Nat => {translate largeStage v phi Fin.elim0 true}) := by
  refine ⟨0, (formulaSize phi : Ordinal.{0}), natCast_lt_epsilon _ _,
    natural_member base_arithmetic ∅ (formulaSize phi), ?_⟩
  intro v
  have present : truth B (translate largeStage v phi Fin.elim0 true) := by
    apply (exact_TranslationTruth B α 0 phi largeStage v Fin.elim0 true).mpr
    exact valid v
  exact raise_cut_rank (exact_ArithmeticTranslationDerivation B baseOperator base_arithmetic
    α 0 phi free largeStage v Fin.elim0 true _ (Set.mem_singleton _) present) zero_le

theorem uniform_basic_arithmetic (B : Positive (Fin 1)) {α : Type} (w : ArithmeticInstance α)
    (basic : match w with | .induction _ => False | _ => True) :
    UniformDerivable B (fun v : α → Nat => {translate largeStage v (arithmeticFormula w) Fin.elim0 true}) := by
  apply uniform_predicate_free_formula B (arithmeticFormula w) ?_ (fun v => arithmeticTruth w _ v)
  cases w with
  | successorNotZero t =>
    change hasPredicate ((arithmeticEmbedding.onFormula _).imp ⊥) = false
    simp only [hasPredicate, arithmetic_hasPredicate, Bool.false_or]
  | successorInjective t u => exact arithmetic_hasPredicate _
  | additionZero t => exact arithmetic_hasPredicate _
  | additionSuccessor t u => exact arithmetic_hasPredicate _
  | multiplicationZero t => exact arithmetic_hasPredicate _
  | multiplicationSuccessor t u => exact arithmetic_hasPredicate _
  | induction theta => exact False.elim basic

theorem uniform_equality_reflexivity (B : Positive (Fin 1)) {α : Type} (t : language.Term α) :
    UniformDerivable B (fun v : α → Nat => {translate largeStage v (t.equal t) Fin.elim0 true}) := by
  apply uniform_predicate_free_formula B (t.equal t) rfl
  intro v
  letI := naturalStructure (belowStage B largeStage)
  exact FirstOrder.Language.Formula.realize_equal.mpr rfl

#print axioms uniform_basic_arithmetic
#print axioms uniform_equality_reflexivity

end LogicLineages.PersistentMarking.Paper16ID1UniformArithmeticProofV1
