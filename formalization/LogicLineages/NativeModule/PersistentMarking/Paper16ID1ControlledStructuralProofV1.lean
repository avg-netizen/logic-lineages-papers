module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledDerivationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledStructuralProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledBaseProofV1

theorem lift_height_member {B H K rho alpha Gamma Delta}
    (laws : SkolemLaws K) (compare : ∀ X, H X ⊆ K X)
    (derived : ControlledDerivation B H rho alpha Gamma) (included : Gamma ⊆ Delta) :
    alpha ∈ K (sequentParameters Delta) :=
  laws.monotone (sequent_parameters_mono included) (compare _ (controlled_height_member derived))

theorem exact_ControlledStructural : ControlledStructural := by
  intro B H K laws compare rho sigma alpha beta Gamma Delta derived
  induction derived generalizing sigma beta Delta with
  | conjunction p oldHeight member conj heights below premises ih =>
    intro cutRanks heightBounds included newHeight
    refine .conjunction p newHeight (included member) conj heights
      (fun i => (below i).trans_le heightBounds) ?_
    intro i
    exact ih i sigma (heights i) (insert (child B p i) Delta) cutRanks le_rfl
      (Set.insert_subset_insert included)
      (lift_height_member laws compare (premises i) (Set.insert_subset_insert included))
  | @disjunction alpha childHeight Gamma p oldHeight member disj i params below premise ih =>
    intro cutRanks heightBounds included newHeight
    have params' : parameters (child B p i) ⊆ K (sequentParameters Delta) :=
      params.trans ((compare _).trans (laws.monotone (sequent_parameters_mono included)))
    exact .disjunction p newHeight (included member) disj i params' (below.trans_le heightBounds)
      (ih sigma childHeight (insert (child B p i) Delta) cutRanks le_rfl
        (Set.insert_subset_insert included)
        (lift_height_member laws compare premise (Set.insert_subset_insert included)))
  | @cut alpha leftHeight rightHeight Gamma p oldHeight params cutBound leftBelow rightBelow left right ihLeft ihRight =>
    intro cutRanks heightBounds included newHeight
    have params' : parameters p ⊆ K (sequentParameters Delta) :=
      params.trans ((compare _).trans (laws.monotone (sequent_parameters_mono included)))
    exact .cut p newHeight params' (cutBound.trans_le cutRanks)
      (leftBelow.trans_le heightBounds) (rightBelow.trans_le heightBounds)
      (ihLeft sigma leftHeight (insert p Delta) cutRanks le_rfl
        (Set.insert_subset_insert included)
        (lift_height_member laws compare left (Set.insert_subset_insert included)))
      (ihRight sigma rightHeight (insert (dual p) Delta) cutRanks le_rfl
        (Set.insert_subset_insert included)
        (lift_height_member laws compare right (Set.insert_subset_insert included)))

#print axioms exact_ControlledStructural

end LogicLineages.PersistentMarking.Paper16ID1ControlledStructuralProofV1
