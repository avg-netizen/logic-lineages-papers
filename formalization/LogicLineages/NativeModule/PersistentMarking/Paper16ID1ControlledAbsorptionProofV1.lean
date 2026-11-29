module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledAbsorptionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledAbsorptionProofV1

open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledAbsorptionTargetsV1
open Paper16ID1ControlledBaseProofV1

theorem hull_union_eq {H : OrdinalOperator} (laws : SkolemLaws H)
    (X Y : Set Ordinal.{0}) (included : X ⊆ H Y) : H (X ∪ Y) = H Y :=
  Set.Subset.antisymm
    (laws.absorption Y (X ∪ Y) (Set.union_subset included (laws.extensive Y)))
    (laws.monotone Set.subset_union_right)

theorem exact_ControlledAbsorption : ControlledAbsorption := by
  intro B H laws X rho alpha Gamma derived
  induction derived with
  | conjunction p heightMember member conj heights below premises ih =>
    intro included
    have same := hull_union_eq laws X _ included
    refine .conjunction p (by simpa only [extend, same] using heightMember) member conj heights below ?_
    intro i
    exact ih i (included.trans (laws.monotone (sequent_parameters_mono (Set.subset_insert _ _))))
  | disjunction p heightMember member disj i params below premise ih =>
    intro included
    have same := hull_union_eq laws X _ included
    exact .disjunction p (by simpa only [extend, same] using heightMember) member disj i
      (by simpa only [extend, same] using params) below
      (ih (included.trans (laws.monotone (sequent_parameters_mono (Set.subset_insert _ _)))))
  | cut p heightMember params cutBound leftBelow rightBelow left right ihLeft ihRight =>
    intro included
    have same := hull_union_eq laws X _ included
    exact .cut p (by simpa only [extend, same] using heightMember)
      (by simpa only [extend, same] using params) cutBound leftBelow rightBelow
      (ihLeft (included.trans (laws.monotone (sequent_parameters_mono (Set.subset_insert _ _)))))
      (ihRight (included.trans (laws.monotone (sequent_parameters_mono (Set.subset_insert _ _)))))

#print axioms exact_ControlledAbsorption

end LogicLineages.PersistentMarking.Paper16ID1ControlledAbsorptionProofV1
