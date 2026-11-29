module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusNumericTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowRawContextAlgorithm (focus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (encodePair)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)

def filteredFocus (Ann : Program 1) (i q r : Nat) : Option (Nat × Nat) :=
  (focus i q r).filter (fun p => evaluate Ann (p.1 ::ᵥ nil) == evaluate Ann (p.2 ::ᵥ nil))

/-- Evaluate the installed physical comparison at the exact output of
the original focus. Failure or mismatched actual annotations returns zero. -/
def TypedFocusEvaluation : Prop :=
  ∀ (Ann : Program 1) (i q r : Nat),
    evaluate (typedFocus Ann) (i ::ᵥ q ::ᵥ r ::ᵥ nil) = encodePair (filteredFocus Ann i q r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusNumericTargetsV1
