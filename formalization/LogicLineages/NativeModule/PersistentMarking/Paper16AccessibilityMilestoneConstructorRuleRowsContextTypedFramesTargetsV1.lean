module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusNumericTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowRawContextAlgorithm (Frame)
open NumberedWindowInternalSparseRawFunctionFrame (encodeFrame)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (lambdaAndFunctionFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (framesWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)

def typedConstructorFrames (Ann : Program 1) : Program 3 :=
  framesWith (typedFocus Ann) lambdaAndFunctionFrames

def constructorFocusWitness (w : Nat) : Bool :=
  match unpackNode w with
  | some (2,[_,_]) | some (3,[_,_]) | some (4,[_,_]) => true
  | _ => false

def sameFrameType (Ann : Program 1) (next : Frame) : Bool :=
  evaluate Ann (next.1 ::ᵥ nil) == evaluate Ann (next.2.2 ::ᵥ nil)

def typedFallbackValue (Ann : Program 1) (q w r : Nat) : Option Frame :=
  if constructorFocusWitness w then (fallbackValue q w r).filter (sameFrameType Ann)
  else fallbackValue q w r

/-- The exact ordering and witness coordinate are those of the original
context fallback. Only the tested constructor focus can fail additionally. -/
def TypedConstructorFrameEvaluation : Prop :=
  ∀ (Ann : Program 1) (q w r : Nat),
    evaluate (typedConstructorFrames Ann) (q ::ᵥ w ::ᵥ r ::ᵥ nil) =
      encodeFrame (typedFallbackValue Ann q w r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
