module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NaturalChainTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationSubstitutionProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1NaturalInductionSyntaxProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1NaturalChainTargetsV1 Paper16ID1FiniteSyntaxProofV1 Paper16ID1TranslationSubstitutionProofV1

theorem successor_translation {α : Type} (theta : Formula (α ⊕ Fin 1))
    (a : Ordinal.{0}) (v : α → Nat) (n : Nat) (sign : Bool) :
    translate a (Sum.elim v ![n]) (successorInstance theta) Fin.elim0 sign =
      translate a (Sum.elim v ![n + 1]) theta Fin.elim0 sign := by
  unfold successorInstance
  rw [exact_TranslationSubstitution]
  congr 1
  funext x
  cases x with
  | inl x => rfl
  | inr x =>
    have same : x = 0 := Subsingleton.elim _ _
    subst x
    rfl

theorem zero_instance_translation {α : Type} (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) (sign : Bool) :
    translate Paper16ID1FiniteBoundsTargetsV1.largeStage v
      (instantiate theta (arithmeticEmbedding.onTerm OrdinaryArithmetic.zeroTerm)) Fin.elim0 sign =
      instanceFormula theta v 0 sign := by
  rw [exact_InstantiateTranslation]
  rfl

theorem step_schema_negative {α : Type} (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) :
    translate Paper16ID1FiniteBoundsTargetsV1.largeStage v
      (allOne (theta.imp (successorInstance theta))) Fin.elim0 false = counterexample theta v := by
  rw [exact_AllOneTranslation]
  change InfFormula.existential (fun n => .conjunction
      (translate _ (Sum.elim v ![n]) theta Fin.elim0 true)
      (translate _ (Sum.elim v ![n]) (successorInstance theta) Fin.elim0 false)) = _
  congr 1
  funext n
  rw [successor_translation]
  rfl

#print axioms successor_translation
#print axioms zero_instance_translation
#print axioms step_schema_negative

end LogicLineages.PersistentMarking.Paper16ID1NaturalInductionSyntaxProofV1
