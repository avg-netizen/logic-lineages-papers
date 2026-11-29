module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusReplaceTargetsV1

open NumberedWindowFieldAlgorithm (unpack)
open NumberedWindowRawContextAlgorithm (focus)

/-- The original successful focus keeps the whole common prefix and
suffix at the actual selected position in both decoded original lists. -/
def ContextFocusReplace : Prop :=
  ∀ (i q r a b : Nat) (qs rs : List Nat),
    unpack q = some qs → unpack r = some rs → focus i q r = some (a,b) →
    ∃ front tail : List Nat, front.length = i ∧ qs = front ++ a :: tail ∧ rs = front ++ b :: tail

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusReplaceTargetsV1
