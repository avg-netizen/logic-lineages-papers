module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SemanticCollapseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CriticalClosureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CollapseContextProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CollapseIndexProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedRuleClosureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedFragmentProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedTruthBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedSoundnessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CappedMonotonicProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SourceCollapseOrderProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionSetupProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1SemanticCollapseProofV1

open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1BoundedTruthTargetsV1
open Paper16ID1BoundedSoundnessTargetsV1 Paper16ID1SemanticCollapseTargetsV1
open Paper16ID1CollapseStepTargetsV2 Paper16ID1CollapseIndexTargetsV1
open Paper16ID1CriticalClosureProofV1 Paper16ID1CollapseContextProofV1
open Paper16ID1CollapseIndexProofV1 Paper16ID1BoundedLogicalProofV1
open Paper16ID1BoundedRuleClosureProofV1 Paper16ID1BoundedFragmentProofV1
open Paper16ID1BoundedTruthBaseProofV1 Paper16ID1BoundedSoundnessProofV1
open Paper16ID1CappedMonotonicProofV1 Paper16ID1SourceCollapseOrderProofV1
open Paper16ID1ControlledReductionSetupProofV1 Paper16ID1ControlledBaseProofV1
open Paper16ID1InitialControlProofV1 Paper16PohlersOperatorProofV1
open scoped Ordinal

theorem exact_RelativeSemanticCollapse : RelativeSemanticCollapse := by
  classical
  intro B g beta
  have allHeights : ∀ beta : Ordinal.{0}, CollapseAt B beta := fun beta =>
    Ordinal.lt_wf.induction (C := CollapseAt B) beta (fun beta ih => by
      intro g Gamma hg fragment closed derived
      by_contra absent
      have laws := exact_SourceOperatorSkolem Omega g
      have fullClosed := insert_closed closed (closure_closed B g)
      have absorb := absorb_closed_parameters laws _ fullClosed
      have gBelow : g ≤ collapseIndex g beta := by
        simpa only [collapseIndex, add_zero] using
          (add_le_add_iff_left g).mpr (zero_le : (0 : Ordinal.{0}) ≤ Ordinal.omega0 ^ beta)
      cases derived with
      | conjunction p heightMember member conj heights below premises =>
        have rootMember : p ∈ Gamma := by
          rcases Set.mem_insert_iff.mp member with same | member
          · subst p; cases conj
          · exact member
        have pFragment := fragment p rootMember
        have pClosed : parameters p ⊆ H g ∅ := fun _ ha => closed ⟨p, rootMember, ha⟩
        have every : ∀ i, cappedTruth B Omega (cap g beta) (child B p i) := by
          intro i
          have childFragment := fragment_child B Omega p pFragment i
          have childClosed := closed_conjunction_child B (H g) Omega _ (exact_SourceInitialControl g)
            p pFragment conj pClosed i
          have smaller := ih (heights i) (below i) g (insert (child B p i) Gamma) hg
            (insert_fragment fragment childFragment) (insert_closed closed childClosed) (swap_closure (premises i))
          have compared : cap g (heights i) ≤ cap g beta :=
            exact_SourceCollapseMonotone (exact_CollapseIndexStep g beta (heights i) (below i)).1.le
          exact capped_monotone B Omega _ _ (child B p i) childFragment compared
            (capped_choice_from_absent fragment compared absent smaller)
        exact absent ⟨p, rootMember, exact_CappedConjunction B Omega _ p pFragment conj every⟩
      | disjunction p heightMember member disj i params below premise =>
        rcases Set.mem_insert_iff.mp member with same | rootMember
        · subst p
          exact absent (exact_CriticalClosureStep B beta _ below (ih _ below) g Gamma i.down
            hg fragment closed premise)
        · have pFragment := fragment p rootMember
          have childFragment := fragment_child B Omega p pFragment i
          have childClosed := params.trans absorb
          have smaller := ih _ below g (insert (child B p i) Gamma) hg
            (insert_fragment fragment childFragment) (insert_closed closed childClosed) (swap_closure premise)
          have compared : cap g _ ≤ cap g beta :=
            exact_SourceCollapseMonotone (exact_CollapseIndexStep g beta _ below).1.le
          have selected := capped_monotone B Omega _ _ (child B p i) childFragment compared
            (capped_choice_from_absent fragment compared absent smaller)
          have enlargedChild := childClosed.trans (exact_SourceOperatorIndexMonotone Omega ∅ gBelow)
          exact absent ⟨p, rootMember, exact_CappedDisjunction B (H (collapseIndex g beta)) Omega _
            (exact_SourceInitialControl (collapseIndex g beta)) p pFragment disj i enlargedChild selected⟩
      | cut p heightMember params cutBound leftBelow rightBelow left right =>
        have pFragment := cut_rank_fragment Omega p cutBound
        have pClosed := params.trans absorb
        have dualClosed : parameters (dual p) ⊆ H g ∅ := by rw [parameters_dual]; exact pClosed
        have smallerLeft := ih _ leftBelow g (insert p Gamma) hg
          (insert_fragment fragment pFragment.1) (insert_closed closed pClosed) (swap_closure left)
        have smallerRight := ih _ rightBelow g (insert (dual p) Gamma) hg
          (insert_fragment fragment pFragment.2) (insert_closed closed dualClosed) (swap_closure right)
        have comparedLeft : cap g _ ≤ cap g beta :=
          exact_SourceCollapseMonotone (exact_CollapseIndexStep g beta _ leftBelow).1.le
        have comparedRight : cap g _ ≤ cap g beta :=
          exact_SourceCollapseMonotone (exact_CollapseIndexStep g beta _ rightBelow).1.le
        have hp := capped_monotone B Omega _ _ p pFragment.1 comparedLeft
          (capped_choice_from_absent fragment comparedLeft absent smallerLeft)
        have hn := capped_monotone B Omega _ _ (dual p) pFragment.2 comparedRight
          (capped_choice_from_absent fragment comparedRight absent smallerRight)
        exact (exact_CappedDualTruth B Omega (cap g beta) p).mp hn hp)
  exact allHeights beta g

#print axioms exact_RelativeSemanticCollapse

end LogicLineages.PersistentMarking.Paper16ID1SemanticCollapseProofV1
