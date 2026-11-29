module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptance (branch constantZero)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTickTargets (ActualFallback)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1
  (frameFields frameWitness emitChildren)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (lambdaAndFunctionFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)

def pairedWith (focus : Program 3) (slot : Nat) : Program 3 :=
  .composition focus ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]

def childFrameWith (focus : Program 3) (slot : Nat) : Program 3 :=
  .composition (branch (.projection 0) (constantZero 2) emitChildren)
    ![pairedWith focus slot,frameSlot 1 1]

def constructorFrameWith (focus : Program 3) (tag arity slot : Nat) (kept : List Nat) : Program 3 :=
  branch (frameFields tag arity kept) (constantZero 3) (childFrameWith focus slot)

def framesWith (focus : Program 3) (other : Program 3) : Program 3 :=
  branch (frameWitness 2)
    (branch (frameWitness 3)
      (branch (frameWitness 4) other (constructorFrameWith focus 5 5 4 [0,1,2,3]))
      (constructorFrameWith focus 5 5 3 [0,1,2,4]))
    (constructorFrameWith focus 4 2 1 [0])

/-- The same source frame program with actual occurrence guards attached
at the three original constructor context cases. -/
def completeMemberFrames : Program 3 := framesWith focusChecked lambdaAndFunctionFrames

def CompleteMemberFramesCalibration : Prop := ActualFallback completeMemberFrames

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1
