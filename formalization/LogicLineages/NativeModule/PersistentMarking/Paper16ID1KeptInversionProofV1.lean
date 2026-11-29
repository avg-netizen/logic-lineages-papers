module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SemanticCollapseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledInversionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledAbsorptionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1KeptInversionProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryTranslationTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1SemanticCollapseTargetsV1 Paper16ID1ControlledInversionProofV1
open Paper16ID1ControlledAbsorptionProofV1 Paper16ID1ControlledReductionSetupProofV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1TranslationShapeProofV1

theorem kept_inversion {B H rho alpha Gamma} (laws : SkolemLaws H) (p : InfFormula)
    (conj : conjunctive p = true) (i : Index p) (params : parameters p ⊆ H ∅)
    (derived : ControlledDerivation B H rho alpha (insert p Gamma)) :
    ControlledDerivation B H rho alpha (insert (child B p i) Gamma) := by
  have inverted := exact_ControlledInversion B H laws rho p conj i alpha _ derived
  have thinned : ControlledDerivation B (extend H (parameters p)) rho alpha (insert (child B p i) Gamma) :=
    controlled_weaken (extend_skolem laws (parameters p)) inverted (by
      intro q hq
      simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at hq ⊢
      tauto)
  exact exact_ControlledAbsorption B H laws (parameters p) rho alpha _ thinned
    (params.trans (laws.monotone (Set.empty_subset _)))

theorem body_parameters_subset (B : Positive (Fin 1)) (Omega : Ordinal.{0}) (n : Nat) :
    parameters (translate Omega ![n] B.formula Fin.elim0 true) ⊆ {Omega} := by
  rw [exact_TranslationParameters]
  split
  · exact Set.Subset.rfl
  · exact Set.empty_subset _

theorem negative_closure_parameters (B : Positive (Fin 1)) (Omega : Ordinal.{0}) :
    parameters (negativeClosure B Omega) = {Omega} := by
  ext a
  change (∃ n : Nat, a ∈ parameters (translate Omega ![n] B.formula Fin.elim0 true) ∨ a = Omega) ↔ a = Omega
  constructor
  · rintro ⟨n, member | equal⟩
    · exact body_parameters_subset B Omega n member
    · exact equal
  · intro equal
    exact ⟨0, Or.inr equal⟩

theorem closure_pair_parameters (B : Positive (Fin 1)) (Omega : Ordinal.{0}) (n : Nat) :
    parameters (.conjunction (translate Omega ![n] B.formula Fin.elim0 true) (.member Omega n false)) = {Omega} := by
  apply Set.Subset.antisymm
  · exact Set.union_subset (body_parameters_subset B Omega n) Set.Subset.rfl
  · exact Set.subset_union_right

theorem negative_closure_not_fragment (B : Positive (Fin 1)) (Omega : Ordinal.{0}) :
    ¬ Paper16ID1BoundedTruthTargetsV1.OmegaFragment Omega (negativeClosure B Omega) := by
  intro h
  exact (lt_irrefl Omega) (h 0).2

#print axioms kept_inversion
#print axioms negative_closure_parameters
#print axioms negative_closure_not_fragment

end LogicLineages.PersistentMarking.Paper16ID1KeptInversionProofV1
