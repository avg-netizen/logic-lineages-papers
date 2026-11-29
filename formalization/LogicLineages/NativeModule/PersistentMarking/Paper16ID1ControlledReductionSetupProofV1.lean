module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledStructuralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledAbsorptionProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1ControlledReductionTargetsV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1ControlledStructuralProofV1
open Paper16ID1ControlledAbsorptionProofV1

theorem controlled_weaken {B H rho alpha Gamma Delta} (laws : SkolemLaws H)
    (derived : ControlledDerivation B H rho alpha Gamma) (included : Gamma ⊆ Delta) :
    ControlledDerivation B H rho alpha Delta :=
  exact_ControlledStructural B H H laws (fun _ => Set.Subset.rfl)
    rho rho alpha alpha Gamma Delta derived le_rfl le_rfl included
    (laws.monotone (sequent_parameters_mono included) (controlled_height_member derived))

theorem insert_control_eq {H : OrdinalOperator} (laws : SkolemLaws H)
    (p : InfFormula) (Gamma : Set InfFormula) (params : parameters p ⊆ H (sequentParameters Gamma)) :
    H (sequentParameters (insert p Gamma)) = H (sequentParameters Gamma) := by
  rw [sequent_parameters_insert]
  exact hull_union_eq laws _ _ params

theorem drop_controlled_formula {H : OrdinalOperator} (laws : SkolemLaws H)
    (p : InfFormula) (Delta Gamma : Set InfFormula)
    (params : parameters p ⊆ H (sequentParameters Gamma)) (included : Delta ⊆ insert p Gamma) :
    H (sequentParameters Delta) ⊆ H (sequentParameters Gamma) := by
  rw [← insert_control_eq laws p Gamma params]
  exact laws.monotone (sequent_parameters_mono included)

theorem max_height_member {H : OrdinalOperator} {X : Set Ordinal.{0}} {a b : Ordinal.{0}}
    (ha : a ∈ H X) (hb : b ∈ H X) : max a b ∈ H X := by
  rcases le_total a b with below | below
  · simpa only [max_eq_right below] using hb
  · simpa only [max_eq_left below] using ha

#print axioms controlled_weaken
#print axioms insert_control_eq
#print axioms drop_controlled_formula

end LogicLineages.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
