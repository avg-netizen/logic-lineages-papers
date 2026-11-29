module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SourceCollapseOrderTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersHullProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InitialControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedSoundnessProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1SourceCollapseOrderProofV1

open Paper16PohlersHullTargetsV1 Paper16PohlersOperatorTargetsV1
open Paper16PohlersOperatorProofV1 Paper16PohlersHullProofV1
open Paper16OrdinalOmegaCriticalProofV1 Paper16OrdinalHullCollapseProofV1
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1SourceCollapseOrderTargetsV1
open Paper16ID1InitialControlProofV1 Paper16ID1BoundedSoundnessProofV1

theorem exact_SourceCollapseCountable : SourceCollapseCountable := by
  intro a
  rw [exact_SourceCollapseMatches (Ordinal.omega 1) exact_OmegaOneStrongCritical a]
  exact (exact_RecursiveCollapseLaws (Ordinal.omega 1) a).2.1

theorem exact_SourceCollapseMonotone : SourceCollapseMonotone := by
  intro a b below
  apply le_of_not_gt
  intro contrary
  have left : sourceCollapse (Ordinal.omega 1) b ∈ sourceOperator (Ordinal.omega 1) a ∅ ∩ Set.Iio (Ordinal.omega 1) := by
    rw [exact_SourceOperatorTransitive a]
    exact contrary
  have member := exact_SourceOperatorIndexMonotone (Ordinal.omega 1) ∅ below left.1
  have impossible : sourceCollapse (Ordinal.omega 1) b < sourceCollapse (Ordinal.omega 1) b := by
    change sourceCollapse (Ordinal.omega 1) b ∈ Set.Iio (sourceCollapse (Ordinal.omega 1) b)
    rw [← exact_SourceOperatorTransitive b]
    exact ⟨member, left.2⟩
  exact lt_irrefl _ impossible

theorem exact_SourceCollapseRestrictedStrict : SourceCollapseRestrictedStrict := by
  intro a b below member
  have closed := (exact_SeededSourceClosure (Ordinal.omega 1) a
    (fun c _ => sourceCollapse (Ordinal.omega 1) c) ∅).1
  have image : sourceCollapse (Ordinal.omega 1) b ∈ sourceOperator (Ordinal.omega 1) a ∅ :=
    closed.2.2.2 b member below
  exact ((exact_SourceInitialControl a).initial _ (exact_SourceCollapseCountable b)).mp image

theorem exact_SourceCollapseBelowBH : SourceCollapseBelowBH := by
  intro a below member
  exact exact_SourceCollapseRestrictedStrict _ a below member

theorem exact_SourceStageBelowBH : SourceStageBelowBH := by
  intro B a alpha n below member derived
  obtain ⟨b, stagedBelow, staged⟩ := exact_SourceStageExtraction B a alpha n derived
  exact ⟨b, stagedBelow.trans (exact_SourceCollapseBelowBH a below member), staged⟩

#print axioms exact_SourceCollapseCountable
#print axioms exact_SourceCollapseMonotone
#print axioms exact_SourceCollapseRestrictedStrict
#print axioms exact_SourceCollapseBelowBH
#print axioms exact_SourceStageBelowBH

end LogicLineages.PersistentMarking.Paper16ID1SourceCollapseOrderProofV1
