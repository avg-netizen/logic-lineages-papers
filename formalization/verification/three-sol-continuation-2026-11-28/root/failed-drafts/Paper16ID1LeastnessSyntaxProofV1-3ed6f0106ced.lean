module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveRelabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessSyntaxProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticSchemas SourceComputabilityFormulaSupportProof ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1LeastnessSequentTargetsV1
open Paper16ID1FiniteSyntaxProofV1 Paper16ID1PositiveRelabelProofV1 Paper16ID1InfinitaryTranslationProofV1

theorem invariant_negative {α : Type} (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) (n : Nat) :
    translate largeStage (Sum.elim v ![n]) theta Fin.elim0 false = dual (invariantAt theta v n) := by
  simpa only [Bool.not_true] using exact_TranslationDual (α ⊕ Fin 1) 0 theta largeStage (Sum.elim v ![n]) Fin.elim0 true

theorem leastness_antecedent_negative (B : Positive (Fin 1)) {α : Type}
    (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) :
    translate largeStage v (allOne ((replacedBody B theta).imp theta)) Fin.elim0 false = invariantCounterexample B theta v := by
  rw [exact_AllOneTranslation]
  change InfFormula.existential (fun n => .conjunction
    (translate largeStage (Sum.elim v ![n]) (replacedBody B theta) Fin.elim0 true)
    (translate largeStage (Sum.elim v ![n]) theta Fin.elim0 false)) = _
  congr 1
  funext n
  rw [invariant_negative]
  rfl

theorem predicate_object_negative {α : Type} (v : α → Nat) (n : Nat) :
    translate largeStage (Sum.elim v ![n]) predicateAtObject Fin.elim0 false = .member largeStage n false :=
  translate_predicate (.var (.inr (0 : Fin 1))) largeStage (Sum.elim v ![n]) false

theorem leastness_conclusion_positive {α : Type} (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) :
    translate largeStage v (allOne (predicateAtObject.imp theta)) Fin.elim0 true =
      .universal (fun n => .disjunction (.member largeStage n false) (invariantAt theta v n)) := by
  rw [exact_AllOneTranslation]
  change InfFormula.universal (fun n => .disjunction
    (translate largeStage (Sum.elim v ![n]) predicateAtObject Fin.elim0 false)
    (translate largeStage (Sum.elim v ![n]) theta Fin.elim0 true)) = _
  congr 1
  funext n
  rw [predicate_object_negative]

#print axioms leastness_antecedent_negative
#print axioms leastness_conclusion_positive

end LogicLineages.PersistentMarking.Paper16ID1LeastnessSyntaxProofV1
