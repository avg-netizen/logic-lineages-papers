module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2

/-! The selected lexical leaf keeps the installed type and lambda laws. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafPreserveTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (NoGroundLambdaLeaf)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1 (boundFrontWindow)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)

def BoundFrontKeepsStoredType : Prop :=
  ∀ (tag arity : Nat) (T : Program 1) (base : Program 2),
    StoredTypeLeaf tag arity base → StoredTypeLeaf tag arity (boundFrontWindow T base)

def BoundFrontKeepsNoGroundLambda : Prop :=
  ∀ (T : Program 1) (base : Program 2),
    NoGroundLambdaLeaf base → NoGroundLambdaLeaf (boundFrontWindow T base)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafPreserveTargetsV1
