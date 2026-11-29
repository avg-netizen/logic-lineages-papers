module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneArrowClosedTargetsV2

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneArrowClosedProofV2
open Spine NameBridge DecisionInventory DecisionPorts
open Paper16AccessibilityMilestoneArrowClosedTargetsV2

theorem exact_SelfSubtype : SelfSubtype := by
  intro σ
  cases σ with
  | ground => exact List.mem_cons_self
  | arrow σ τ => exact List.mem_cons_self

theorem exact_ArrowClosedOfClosed : ArrowClosedOfClosed := by
  intro K closed σ ρ h
  refine ⟨closed _ h σ ?_, closed _ h ρ ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (exact_SelfSubtype σ))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (exact_SelfSubtype ρ))

#print axioms exact_SelfSubtype
#print axioms exact_ArrowClosedOfClosed

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneArrowClosedProofV2
