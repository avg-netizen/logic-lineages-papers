module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessOperatorTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1LeastnessHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledStructuralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledAbsorptionProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1LeastnessOperatorProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1LeastnessSequentTargetsV1 Paper16ID1LeastnessOperatorTargetsV1
open Paper16ID1LeastnessContextProofV1 Paper16ID1LeastnessHeightProofV1 Paper16ID1UniformIdentityProofV1
open Paper16ID1FiniteBoundsProofV1 Paper16ID1ControlledBaseProofV1
open Paper16ID1ControlledStructuralProofV1 Paper16ID1ControlledAbsorptionProofV1

theorem stage_skolem (b : Ordinal.{0}) : SkolemLaws (stageOperator b) := extend_skolem base_skolem {b}

theorem stage_arithmetic (b : Ordinal.{0}) : ArithmeticHullLaws (stageOperator b) :=
  ⟨fun X => base_arithmetic.zero ({b} ∪ X),
    fun X a ha c hc => base_arithmetic.add ({b} ∪ X) a ha c hc,
    fun X a ha => base_arithmetic.omegaPower ({b} ∪ X) a ha⟩

theorem stage_contains (b : Ordinal.{0}) (X : Set Ordinal.{0}) : baseOperator X ⊆ stageOperator b X :=
  base_skolem.monotone Set.subset_union_right

theorem stage_seed (b : Ordinal.{0}) : b ∈ stageOperator b ∅ :=
  base_skolem.extensive ({b} ∪ ∅) (Or.inl (Set.mem_singleton b))

theorem stage_height_member (b : Ordinal.{0}) (B : Positive (Fin 1)) {α : Type} (theta : Formula (α ⊕ Fin 1)) :
    leastnessHeight B theta b ∈ stageOperator b ∅ :=
  height_in_hull (stage_arithmetic b) ∅ B theta b (stage_contains b ∅ (base_height_member B theta)) (stage_seed b)

theorem stage_enlarge {B rho alpha Gamma} (b : Ordinal.{0})
    (derived : ControlledDerivation B baseOperator rho alpha Gamma) :
    ControlledDerivation B (stageOperator b) rho alpha Gamma :=
  exact_ControlledStructural B baseOperator (stageOperator b) (stage_skolem b) (stage_contains b)
    rho rho alpha alpha Gamma Gamma derived le_rfl le_rfl Set.Subset.rfl
    (stage_contains b _ (controlled_height_member derived))

theorem stage_absorb {B rho alpha Gamma} (b : Ordinal.{0}) (present : b ∈ sequentParameters Gamma)
    (derived : ControlledDerivation B (stageOperator b) rho alpha Gamma) :
    ControlledDerivation B baseOperator rho alpha Gamma := by
  apply exact_ControlledAbsorption B baseOperator base_skolem {b} rho alpha Gamma derived
  intro a member
  have same : a = b := member
  subst a
  exact base_skolem.extensive _ present

theorem stage_atom_parameters (b : Ordinal.{0}) (n : Nat) : parameters (.member b n true) ⊆ stageOperator b ∅ := by
  intro a member
  have same : a = b := member
  subst a
  exact stage_seed b

theorem stage_invariant_parameters (b : Ordinal.{0}) {α : Type} (theta : Formula (α ⊕ Fin 1)) (v : α → Nat) (n : Nat) :
    parameters (invariantAt theta v n) ⊆ stageOperator b ∅ :=
  (translation_parameters_base theta (Sum.elim v ![n]) Fin.elim0 true).trans (stage_contains b ∅)

#print axioms stage_height_member
#print axioms stage_absorb

end LogicLineages.PersistentMarking.Paper16ID1LeastnessOperatorProofV1
