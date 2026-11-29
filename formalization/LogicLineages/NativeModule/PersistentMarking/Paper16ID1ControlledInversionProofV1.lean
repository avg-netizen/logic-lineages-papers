module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledInversionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledStructuralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryInversionProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledInversionProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledInversionTargetsV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1ControlledStructuralProofV1
open Paper16ID1InfinitaryInversionProofV1

theorem parameters_removed_cover (p c : InfFormula) (Gamma : Set InfFormula) :
    sequentParameters Gamma ⊆ parameters p ∪ sequentParameters (insert c (Gamma \ {p})) := by
  classical
  rintro a ⟨q, member, contains⟩
  by_cases equal : q = p
  · exact Or.inl (equal ▸ contains)
  · exact Or.inr ⟨q, Set.mem_insert_of_mem _ ⟨member, equal⟩, contains⟩

theorem exact_ControlledInversion : ControlledInversion := by
  intro B H laws rho p conj i alpha Gamma derived
  have extendedLaws := extend_skolem laws (parameters p)
  induction derived with
  | @conjunction alpha Gamma q oldHeight member qConj heights below premises ih =>
    have newHeight : _ ∈ extend H (parameters p) (sequentParameters (insert (child B p i) (_ \ {p}))) :=
      laws.monotone (parameters_removed_cover p (child B p i) _) oldHeight
    by_cases equal : q = p
    · subst q
      exact exact_ControlledStructural B _ _ extendedLaws (fun _ => Set.Subset.rfl)
        rho rho (heights i) _ _ _ (ih i) le_rfl (below i).le
        (repeat_insert p (child B p i) _) newHeight
    · refine .conjunction q newHeight (Set.mem_insert_of_mem _ ⟨member, equal⟩) qConj heights below ?_
      intro j
      have included := move_insert p (child B p i) (child B q j) Gamma
      exact exact_ControlledStructural B _ _ extendedLaws (fun _ => Set.Subset.rfl)
        rho rho (heights j) (heights j) _ _ (ih j) le_rfl le_rfl included
        (lift_height_member extendedLaws (fun _ => Set.Subset.rfl) (ih j) included)
  | @disjunction alpha oldChildHeight Gamma q oldHeight member qDisj j params below premise ih =>
    have different : q ≠ p := by intro equal; subst q; rw [conj] at qDisj; cases qDisj
    have rootIncluded := parameters_removed_cover p (child B p i) Gamma
    have newHeight : alpha ∈ extend H (parameters p) (sequentParameters (insert (child B p i) (Gamma \ {p}))) :=
      laws.monotone rootIncluded oldHeight
    have params' : parameters (child B q j) ⊆
        extend H (parameters p) (sequentParameters (insert (child B p i) (Gamma \ {p}))) :=
      params.trans (laws.monotone rootIncluded)
    have included := move_insert p (child B p i) (child B q j) Gamma
    exact .disjunction q newHeight (Set.mem_insert_of_mem _ ⟨member, different⟩) qDisj j params' below
      (exact_ControlledStructural B _ _ extendedLaws (fun _ => Set.Subset.rfl)
        rho rho oldChildHeight oldChildHeight _ _ ih le_rfl le_rfl included
        (lift_height_member extendedLaws (fun _ => Set.Subset.rfl) ih included))
  | @cut alpha leftHeight rightHeight Gamma q oldHeight params cutBound leftBelow rightBelow left right ihLeft ihRight =>
    have rootIncluded := parameters_removed_cover p (child B p i) Gamma
    have newHeight : alpha ∈ extend H (parameters p) (sequentParameters (insert (child B p i) (Gamma \ {p}))) :=
      laws.monotone rootIncluded oldHeight
    have params' : parameters q ⊆
        extend H (parameters p) (sequentParameters (insert (child B p i) (Gamma \ {p}))) :=
      params.trans (laws.monotone rootIncluded)
    have includedLeft := move_insert p (child B p i) q Gamma
    have includedRight := move_insert p (child B p i) (dual q) Gamma
    exact .cut q newHeight params' cutBound leftBelow rightBelow
      (exact_ControlledStructural B _ _ extendedLaws (fun _ => Set.Subset.rfl)
        rho rho leftHeight leftHeight _ _ ihLeft le_rfl le_rfl includedLeft
        (lift_height_member extendedLaws (fun _ => Set.Subset.rfl) ihLeft includedLeft))
      (exact_ControlledStructural B _ _ extendedLaws (fun _ => Set.Subset.rfl)
        rho rho rightHeight rightHeight _ _ ihRight le_rfl le_rfl includedRight
        (lift_height_member extendedLaws (fun _ => Set.Subset.rfl) ihRight includedRight))

#print axioms exact_ControlledInversion

end LogicLineages.PersistentMarking.Paper16ID1ControlledInversionProofV1
