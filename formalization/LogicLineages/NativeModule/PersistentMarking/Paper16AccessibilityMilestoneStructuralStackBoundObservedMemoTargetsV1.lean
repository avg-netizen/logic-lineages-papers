module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof

/-! Retain exact bound seeds on a physically installed joined typed memo. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralRoundObserverTargets (Preserves)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1 (boundEdgeFront)
open Paper16AccessibilityMilestoneStructuralStackBoundObserverTargetsV1 (boundObserver)

def SelectedMemoPreservesBound : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T V TV baseM : Program 1),
    let Base := joinedBiAuxBase s (boundEdgeFront X) base T V TV baseM
    Preserves (recursiveTypedMemo Base) boundObserver

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundObservedMemoTargetsV1
