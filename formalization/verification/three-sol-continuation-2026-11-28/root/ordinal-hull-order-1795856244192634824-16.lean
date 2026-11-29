module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullOrderTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullOrderProofV1

open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullProofV1
open Paper16OrdinalHullCollapseTargetsV1 Paper16OrdinalHullCollapseProofV1
open Paper16OrdinalHullOrderTargetsV1

theorem exact_HullIndexMonotonicity : HullIndexMonotonicity := by
  intro Omega a b smaller
  have closed := exact_HullClosure Omega b (fun x _ => recursiveCollapse Omega x)
  apply exact_HullMinimality Omega a (fun x _ => recursiveCollapse Omega x)
  refine ⟨closed.1, closed.2.1, closed.2.2.1, closed.2.2.2.1, ?_⟩
  intro x member below
  exact closed.2.2.2.2 x member (below.trans_le smaller)

theorem exact_HullCollapseMonotonicity : HullCollapseMonotonicity := by
  intro Omega a b smaller
  have aLaws := exact_RecursiveCollapseLaws Omega a
  have bLaws := exact_RecursiveCollapseLaws Omega b
  by_contra notOrdered
  have below : recursiveCollapse Omega b < recursiveCollapse Omega a := lt_of_not_ge notOrdered
  exact bLaws.2.2.1 (exact_HullIndexMonotonicity Omega smaller _ (aLaws.2.2.2 _ below))

theorem exact_HullCollapseMemberStrict : HullCollapseMemberStrict := by
  intro Omega a b smaller member
  have closed := exact_HullClosure Omega b (fun x _ => recursiveCollapse Omega x)
  have valueMember : recursiveCollapse Omega a ∈ recursiveHull Omega b :=
    closed.2.2.2.2 a member smaller
  have below := exact_HullCollapseMonotonicity Omega smaller.le
  apply lt_of_le_of_ne below
  intro equal
  exact (exact_RecursiveCollapseLaws Omega b).2.2.1 (equal ▸ valueMember)

#print axioms exact_HullIndexMonotonicity
#print axioms exact_HullCollapseMonotonicity
#print axioms exact_HullCollapseMemberStrict

end LogicLineages.PersistentMarking.Paper16OrdinalHullOrderProofV1
