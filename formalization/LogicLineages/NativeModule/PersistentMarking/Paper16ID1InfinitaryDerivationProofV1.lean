module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDerivationTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDecompositionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryFormulaProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryDerivationProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDerivationTargetsV1 Paper16ID1InfinitaryDecompositionProofV1
open Paper16ID1InfinitaryFormulaProofV1

theorem child_truth_of_no_sequent {B Gamma p} (absent : ¬ SequentTruth B Gamma)
    (present : SequentTruth B (insert p Gamma)) : truth B p := by
  obtain ⟨q, member, hq⟩ := present
  rcases Set.mem_insert_iff.mp member with equal | member
  · exact equal ▸ hq
  · exact False.elim (absent ⟨q, member, hq⟩)

theorem exact_InfinitarySoundness : InfinitarySoundness := by
  classical
  intro B rho alpha Gamma derived
  induction derived with
  | conjunction p member conj heights below premises ih =>
    by_contra absent
    have allChildren : ∀ i, truth B (child B p i) := fun i => child_truth_of_no_sequent absent (ih i)
    have hp : truth B p := (exact_TruthDecomposition B p).mpr (by simpa only [conj, if_true] using allChildren)
    exact absent ⟨p, member, hp⟩
  | disjunction p member disj i below premise ih =>
    by_contra absent
    have chosen : truth B (child B p i) := child_truth_of_no_sequent absent ih
    have hp : truth B p := (exact_TruthDecomposition B p).mpr (by simpa only [disj, Bool.false_eq_true, if_false] using Exists.intro i chosen)
    exact absent ⟨p, member, hp⟩
  | cut p cutBound leftBelow rightBelow left right ihLeft ihRight =>
    by_contra absent
    have hp : truth B p := child_truth_of_no_sequent absent ihLeft
    have hn : truth B (dual p) := child_truth_of_no_sequent absent ihRight
    exact (exact_DualTruth B p).mp hn hp

theorem exact_InfinitaryWeakening : InfinitaryWeakening := by
  intro B rho alpha Gamma Delta derived
  induction derived generalizing Delta with
  | conjunction p member conj heights below premises ih =>
    intro included
    exact .conjunction p (included member) conj heights below
      (fun i => ih i _ (Set.insert_subset_insert included))
  | disjunction p member disj i below premise ih =>
    intro included
    exact .disjunction p (included member) disj i below (ih _ (Set.insert_subset_insert included))
  | cut p cutBound leftBelow rightBelow left right ihLeft ihRight =>
    intro included
    exact .cut p cutBound leftBelow rightBelow
      (ihLeft _ (Set.insert_subset_insert included)) (ihRight _ (Set.insert_subset_insert included))

theorem exact_InfinitaryHeightMonotone : InfinitaryHeightMonotone := by
  intro B rho alpha beta Gamma derived below
  cases derived with
  | conjunction p member conj heights heightBounds premises =>
    exact .conjunction p member conj heights (fun i => (heightBounds i).trans_le below) premises
  | disjunction p member disj i heightBound premise =>
    exact .disjunction p member disj i (heightBound.trans_le below) premise
  | cut p cutBound leftBelow rightBelow left right =>
    exact .cut p cutBound (leftBelow.trans_le below) (rightBelow.trans_le below) left right

#print axioms exact_InfinitarySoundness
#print axioms exact_InfinitaryWeakening
#print axioms exact_InfinitaryHeightMonotone

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryDerivationProofV1
