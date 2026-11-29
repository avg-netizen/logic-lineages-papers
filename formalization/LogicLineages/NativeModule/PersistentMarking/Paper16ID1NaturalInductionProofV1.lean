module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NaturalChainTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NaturalChainProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NaturalInductionSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteNegativeConjunctionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformArithmeticProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1NaturalInductionProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1NaturalChainTargetsV1
open Paper16ID1NaturalChainProofV1 Paper16ID1NaturalInductionSyntaxProofV1
open Paper16ID1FiniteNegativeConjunctionProofV1 Paper16ID1UniformLogicalProofV1
open Paper16ID1UniformArithmeticProofV1 Paper16ID1FiniteSyntaxProofV1 Paper16ID1FiniteBoundsProofV1

theorem uniform_natural_induction (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1)) :
    UniformDerivable B (fun v : α → Nat =>
      {translate largeStage v (naturalInductionSchema theta) Fin.elim0 true}) := by
  let initial : Formula α := instantiate theta (arithmeticEmbedding.onTerm OrdinaryArithmetic.zeroTerm)
  let step : Formula α := allOne (theta.imp (successorInstance theta))
  let Gamma : (α → Nat) → Set InfFormula := fun v : α → Nat => insert (translate largeStage v (allOne theta) Fin.elim0 true) ∅
  have completed := uniform_universal (fun v : α → Nat => {instanceFormula theta v 0 false, counterexample theta v})
    (fun v n => instanceFormula theta v n true) (exact_NaturalChainUniform B α theta)
  have allFormula (v : α → Nat) : translate largeStage v (allOne theta) Fin.elim0 true =
      .universal (fun n => instanceFormula theta v n true) := exact_AllOneTranslation α theta largeStage v true
  have prepared : UniformDerivable B (fun v => insert (translate largeStage v initial Fin.elim0 false)
      (insert (translate largeStage v step Fin.elim0 false) (Gamma v))) := uniform_weaken completed (by
    intro v p member
    dsimp [initial, step, Gamma]
    rw [zero_instance_translation, step_schema_negative, allFormula]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] at member ⊢
    tauto)
  have negativeAntecedent := uniform_negative_conjunction B Gamma initial step prepared
  have joined := uniform_implication_join B (fun _ : α → Nat => ∅) (initial ⊓ step) (allOne theta) negativeAntecedent
  exact uniform_weaken joined (by
    intro v p member
    simpa only [Set.mem_insert_iff, Set.mem_empty_iff_false, Set.mem_singleton_iff, or_false, naturalInductionSchema, initial, step] using member)

theorem uniform_arithmetic (B : Positive (Fin 1)) {α : Type} (w : ArithmeticInstance α) :
    UniformDerivable B (fun v : α → Nat => {translate largeStage v (arithmeticFormula w) Fin.elim0 true}) := by
  cases w with
  | successorNotZero t => exact uniform_basic_arithmetic B (.successorNotZero t) True.intro
  | successorInjective t u => exact uniform_basic_arithmetic B (.successorInjective t u) True.intro
  | additionZero t => exact uniform_basic_arithmetic B (.additionZero t) True.intro
  | additionSuccessor t u => exact uniform_basic_arithmetic B (.additionSuccessor t u) True.intro
  | multiplicationZero t => exact uniform_basic_arithmetic B (.multiplicationZero t) True.intro
  | multiplicationSuccessor t u => exact uniform_basic_arithmetic B (.multiplicationSuccessor t u) True.intro
  | induction theta => exact uniform_natural_induction B theta

#print axioms uniform_natural_induction
#print axioms uniform_arithmetic

end LogicLineages.PersistentMarking.Paper16ID1NaturalInductionProofV1
