module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedSoundnessTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedRuleClosureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedFragmentProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedTruthBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1BoundedSoundnessProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1BoundedTruthTargetsV1 Paper16ID1BoundedSoundnessTargetsV1
open Paper16ID1BoundedLogicalProofV1 Paper16ID1BoundedRuleClosureProofV1
open Paper16ID1BoundedFragmentProofV1 Paper16ID1BoundedTruthBaseProofV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1InitialControlProofV1

theorem insert_fragment {Omega Gamma p} (root : FragmentSequent Omega Gamma) (point : OmegaFragment Omega p) :
    FragmentSequent Omega (insert p Gamma) := by
  intro q member
  rcases Set.mem_insert_iff.mp member with equal | member
  · exact equal ▸ point
  · exact root q member

theorem insert_closed {H Gamma p} (root : ClosedSequent H Gamma) (point : parameters p ⊆ H ∅) :
    ClosedSequent H (insert p Gamma) := by
  change sequentParameters (insert p Gamma) ⊆ H ∅
  rw [sequent_parameters_insert]
  exact Set.union_subset point root

theorem capped_child_of_absent {B Omega theta Gamma p}
    (absent : ¬ CappedSequentTruth B Omega theta Gamma)
    (present : CappedSequentTruth B Omega theta (insert p Gamma)) : cappedTruth B Omega theta p := by
  obtain ⟨q, member, hq⟩ := present
  rcases Set.mem_insert_iff.mp member with equal | member
  · exact equal ▸ hq
  · exact False.elim (absent ⟨q, member, hq⟩)

theorem exact_BoundedSoundness : BoundedSoundness := by
  classical
  intro B H Omega theta laws control alpha Gamma derived
  induction derived with
  | conjunction p heightMember member conj heights below premises ih =>
    intro fragment closed
    by_contra absent
    have pFragment := fragment p member
    have pClosed : parameters p ⊆ H ∅ := fun _ ha => closed ⟨p, member, ha⟩
    have every : ∀ i, cappedTruth B Omega theta (Paper16ID1InfinitaryDecompositionTargetsV1.child B p i) := by
      intro i
      exact capped_child_of_absent absent (ih i
        (insert_fragment fragment (fragment_child B Omega p pFragment i))
        (insert_closed closed (closed_conjunction_child B H Omega theta control p pFragment conj pClosed i)))
    exact absent ⟨p, member, exact_CappedConjunction B Omega theta p pFragment conj every⟩
  | disjunction p heightMember member disj i params below premise ih =>
    intro fragment closed
    by_contra absent
    have pFragment := fragment p member
    have childClosed := params.trans (absorb_closed_parameters laws _ closed)
    have chosen := capped_child_of_absent absent (ih
      (insert_fragment fragment (fragment_child B Omega p pFragment i)) (insert_closed closed childClosed))
    exact absent ⟨p, member, exact_CappedDisjunction B H Omega theta control p pFragment disj i childClosed chosen⟩
  | cut p heightMember params cutBound leftBelow rightBelow left right ihLeft ihRight =>
    intro fragment closed
    by_contra absent
    have pFragment := cut_rank_fragment Omega p cutBound
    have pClosed := params.trans (absorb_closed_parameters laws _ closed)
    have dualClosed : parameters (dual p) ⊆ H ∅ := by rw [parameters_dual]; exact pClosed
    have hp := capped_child_of_absent absent
      (ihLeft (insert_fragment fragment pFragment.1) (insert_closed closed pClosed))
    have hn := capped_child_of_absent absent
      (ihRight (insert_fragment fragment pFragment.2) (insert_closed closed dualClosed))
    exact (exact_CappedDualTruth B Omega theta p).mp hn hp

theorem exact_SourceStageExtraction : SourceStageExtraction := by
  intro B a alpha n derived
  have control := exact_SourceInitialControl a
  have bounded := exact_BoundedSoundness B _ (Ordinal.omega 1) _ (exact_SourceOperatorSkolem (Ordinal.omega 1) a)
    control alpha {InfFormula.member (Ordinal.omega 1) n true} derived
    (by intro p member; have equal : p = InfFormula.member (Ordinal.omega 1) n true := member; subst p; exact le_rfl)
    (by
      rintro b ⟨p, member, contains⟩
      have equal : p = InfFormula.member (Ordinal.omega 1) n true := member
      subst p
      have same : b = Ordinal.omega 1 := contains
      subst b
      exact control.omegaMember)
  obtain ⟨p, member, hp⟩ := bounded
  have equal : p = InfFormula.member (Ordinal.omega 1) n true := member
  subst p
  simpa only [cappedTruth, if_pos rfl, if_true] using hp

#print axioms exact_BoundedSoundness
#print axioms exact_SourceStageExtraction

end LogicLineages.PersistentMarking.Paper16ID1BoundedSoundnessProofV1
