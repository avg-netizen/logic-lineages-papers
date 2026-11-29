module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessEmbeddingTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessStageProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteNegativeConjunctionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformPropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessEmbeddingProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators PositiveArithmeticSchemas SourceComputabilityFormulaSupportProof ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1 Paper16ID1InfinitaryRankTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1LeastnessSequentTargetsV1 Paper16ID1LeastnessEmbeddingTargetsV1
open Paper16ID1LeastnessStageProofV1 Paper16ID1LeastnessHeightProofV1 Paper16ID1LeastnessSyntaxProofV1
open Paper16ID1FiniteLogicalProofV1 Paper16ID1FiniteNegativeConjunctionProofV1
open Paper16ID1UniformLogicalProofV1 Paper16ID1UniformPropositionalProofV1
open Paper16ID1UniformIdentityProofV1 Paper16ID1FiniteBoundsProofV1

theorem exact_LeastnessEmbedding : LeastnessEmbedding := by
  intro B alpha theta
  let values := fun pair : (alpha → Nat) × Nat => Sum.elim pair.1 ![pair.2]
  let counter := invariantCounterexample B theta
  have staged : UniformDerivable B (fun pair : (alpha → Nat) × Nat =>
      insert (.member largeStage pair.2 false) (insert (invariantAt theta pair.1 pair.2) {counter pair.1})) :=
    ⟨formulaSize (replacedBody B theta) + 1, leastnessHeight B theta largeStage,
      height_below B theta largeStage le_rfl, large_height_member B theta,
      fun pair => leastness_stage_all B theta largeStage pair.1 pair.2⟩
  have prepared : UniformDerivable B (fun pair : (alpha → Nat) × Nat =>
      insert (translate largeStage (values pair) predicateAtObject Fin.elim0 false)
        (insert (translate largeStage (values pair) theta Fin.elim0 true) {counter pair.1})) := by
    simpa only [values, predicate_object_negative, invariantAt] using staged
  have joined := uniform_disjunction_join (fun pair : (alpha → Nat) × Nat => {counter pair.1})
    (fun pair => translate largeStage (values pair) predicateAtObject Fin.elim0 false)
    (fun pair => translate largeStage (values pair) theta Fin.elim0 true)
    (formulaSize (predicateAtObject : Formula (alpha ⊕ Fin 1)) + 1) (formulaSize theta + 1)
    (fun pair => translation_cut_bound predicateAtObject (values pair) Fin.elim0 false)
    (fun pair => translation_cut_bound theta (values pair) Fin.elim0 true)
    (fun pair => translation_parameters_base predicateAtObject (values pair) Fin.elim0 false)
    (fun pair => translation_parameters_base theta (values pair) Fin.elim0 true)
    (uniform_reindex (uniform_signed_identity B (predicateAtObject : Formula (alpha ⊕ Fin 1)) false) values)
    (uniform_reindex (uniform_signed_identity B theta true) values) prepared
  have branches : UniformDerivable B (fun pair : (alpha → Nat) × Nat =>
      insert (.disjunction (.member largeStage pair.2 false) (invariantAt theta pair.1 pair.2)) {counter pair.1}) := by
    simpa only [values, predicate_object_negative, invariantAt] using joined
  have completed := uniform_universal (fun v : alpha → Nat => {counter v})
    (fun v n => .disjunction (.member largeStage n false) (invariantAt theta v n)) branches
  let antecedent : Formula alpha := allOne ((replacedBody B theta).imp theta)
  let conclusion : Formula alpha := allOne (predicateAtObject.imp theta)
  have premise : UniformDerivable B (fun v : alpha → Nat => insert
      (translate largeStage v antecedent Fin.elim0 false)
      (insert (translate largeStage v conclusion Fin.elim0 true) ∅)) := uniform_weaken completed (by
    intro v p member
    dsimp [antecedent, conclusion]
    rw [leastness_antecedent_negative, leastness_conclusion_positive]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false] at member ⊢
    tauto)
  have finalProof := uniform_implication_join B (fun _ : alpha → Nat => ∅) antecedent conclusion premise
  exact uniform_weaken finalProof (by
    intro v p member
    simpa only [Set.mem_insert_iff, Set.mem_empty_iff_false, Set.mem_singleton_iff, or_false,
      leastnessSchema, replacedBody, antecedent, conclusion] using member)

#print axioms exact_LeastnessEmbedding

end LogicLineages.PersistentMarking.Paper16ID1LeastnessEmbeddingProofV1
