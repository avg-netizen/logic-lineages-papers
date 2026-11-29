module

public import LogicLineages.NativeModule.PersistentMarking.DecisionSourceUniverse

@[expose] public section

/-! Frozen before proof (local Fable-trio round, 28 November 2026, root lane): field 1
(`arrowClosed`) of `Paper16AccessibilityMilestoneSubstitutionInduction…SubstitutionRows` for every
subtype-closed source window. It is a fact about the list of types alone. -/

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneArrowClosedTargetsV2
open Spine NameBridge DecisionInventory DecisionPorts

def SelfSubtype : Prop := ∀ σ : Ty, σ ∈ TypeSupport.subtypes σ

/-- A subtype-closed window contains both components of each of its arrow types. -/
def ArrowClosedOfClosed : Prop :=
  ∀ K : List Ty, DecisionSourceUniverse.Closed K →
    ∀ σ ρ : Ty, (.arrow σ ρ : Ty) ∈ K → σ ∈ K ∧ ρ ∈ K

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneArrowClosedTargetsV2
