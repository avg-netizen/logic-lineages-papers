module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessEmbeddingTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteConjunctionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteProjectionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteQuantifierProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteExistentialProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteEqualityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformArithmeticProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1NaturalInductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteEmbeddingCoreProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1FiniteSequentTargetsV1 Paper16ID1LeastnessEmbeddingTargetsV1
open Paper16ID1FiniteLogicalProofV1 Paper16ID1FiniteConjunctionProofV1 Paper16ID1FiniteProjectionProofV1
open Paper16ID1FiniteQuantifierProofV1 Paper16ID1FiniteExistentialProofV1 Paper16ID1FiniteEqualityProofV1
open Paper16ID1UniformArithmeticProofV1 Paper16ID1NaturalInductionProofV1
open Paper16ID1UniformIdentityProofV1 Paper16ID1FiniteBoundsProofV1

theorem exact_FiniteEmbeddingFromLeastness : FiniteEmbeddingFromLeastness := by
  intro leastness B alpha Gamma phi ⟨derived⟩
  induction derived with
  | hypothesis member => exact uniform_hypothesis B _ _ member
  | weakening included d ih => exact uniform_weakening included ih
  | implicationIntroduction d ih => exact uniform_implication_introduction _ _ _ ih
  | implicationElimination d e ihd ihe => exact uniform_implication_elimination _ _ _ ihd ihe
  | conjunctionIntroduction d e ihd ihe => exact uniform_conjunction_introduction _ _ _ ihd ihe
  | conjunctionLeft d ih => exact uniform_conjunction_projection _ _ _ true ih
  | conjunctionRight d ih => exact uniform_conjunction_projection _ _ _ false ih
  | explosion d ih => exact uniform_explosion _ _ ih
  | classical d ih => exact uniform_classical _ _ ih
  | universalIntroduction d ih => exact uniform_universal_introduction _ _ ih
  | universalElimination t d ih => exact uniform_universal_elimination _ _ t ih
  | existentialIntroduction t d ih => exact uniform_existential_introduction _ _ t ih
  | existentialElimination d e ihd ihe => exact uniform_existential_elimination _ _ _ ihd ihe
  | equalityReflexivity t =>
    apply uniform_weaken (uniform_equality_reflexivity B t)
    intro v p member
    exact Or.inl member
  | equalityElimination theta t u d e ihd ihe => exact uniform_equality_elimination _ theta t u ihd ihe
  | arithmetic w =>
    apply uniform_weaken (uniform_arithmetic B w)
    intro v p member
    exact Or.inl member
  | inductiveClosure =>
    apply uniform_weaken (uniform_closure_schema B _)
    intro v p member
    dsimp [finiteSequent, contextSequent]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at member ⊢
    tauto
  | inductiveLeastness theta =>
    apply uniform_weaken (leastness B _ theta)
    intro v p member
    exact Or.inl member

#print axioms exact_FiniteEmbeddingFromLeastness

end LogicLineages.PersistentMarking.Paper16ID1FiniteEmbeddingCoreProofV1
