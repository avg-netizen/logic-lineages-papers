module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedBoundaryTransportTargetsV1

/-! Frozen target fcc24078c3bdd28e116a2df0cbd9abcfd898606c5b2fb477f673a8574d0bf19b. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedBoundaryTransportProofV1

open Paper16AccessibilityMilestoneSelectedBoundaryTransportTargetsV1

attribute [local irreducible]
  LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraph.programGraph

theorem exact_BoundaryUpdatePush : BoundaryUpdatePush := by
  intro S K W A c P push boundary
  exact {
    instFree := boundary.instFree
    instBottom := boundary.instBottom
    instEmpty := boundary.instEmpty
    emptyBound := boundary.emptyBound
  }

#print axioms exact_BoundaryUpdatePush
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedBoundaryTransportProofV1
