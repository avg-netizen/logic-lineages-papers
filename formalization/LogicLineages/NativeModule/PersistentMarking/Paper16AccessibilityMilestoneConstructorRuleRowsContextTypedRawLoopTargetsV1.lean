module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunTargets

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowRawContextAlgorithm (RawRoot State tick)
open NumberedWindowInternalSparseRawFunctionFrame (encodeFrame)
open NumberedWindowInternalSparseRawTick (encodeState chosenTick)
open NumberedWindowInternalSparseRawTickTargets (ActualRoot)
open NumberedWindowInternalSparseRawRun (iterateState ownRun)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
  (constructorFocusWitness sameFrameType typedFallbackValue)

/-- Retain the original root result and state layout. A live constructor
context frame survives only when its two child annotations agree. -/
def typedTick (Ann : Program 1) (root : RawRoot) (s : State) : State :=
  match s.2 with
  | none => s
  | some (_,w,_) =>
    let old := tick root s
    if constructorFocusWitness w then (old.1,old.2.filter (sameFrameType Ann)) else old

def typedIterate (Ann : Program 1) (root : RawRoot) : Nat → State → State
  | 0,s => s
  | fuel+1,s => typedIterate Ann root fuel (typedTick Ann root s)

def typedRun (Ann : Program 1) (root : RawRoot) (fuel q w r : Nat) : Bool :=
  (typedIterate Ann root fuel (false,some (q,w,r))).1

def TypedFallbackCalibration (Ann : Program 1) (other : Program 3) : Prop :=
  ∀ q w r, evaluate other (q ::ᵥ w ::ᵥ r ::ᵥ nil) = encodeFrame (typedFallbackValue Ann q w r)

def EncodedTypedRawTick : Prop :=
  ∀ (Ann : Program 1) (root : RawRoot) (p other : Program 3),
    ActualRoot root p → TypedFallbackCalibration Ann other →
    ∀ s : State,
      evaluate (chosenTick p other) (encodeState s ::ᵥ nil) = encodeState (typedTick Ann root s)

def EncodedTypedRawIteration : Prop :=
  ∀ (Ann : Program 1) (root : RawRoot) (p other : Program 3),
    ActualRoot root p → TypedFallbackCalibration Ann other →
    ∀ (fuel : Nat) (s : State),
      evaluate (iterateState p other) (fuel ::ᵥ encodeState s ::ᵥ nil) =
        encodeState (typedIterate Ann root fuel s)

def OwnTypedRawRun : Prop :=
  ∀ (Ann : Program 1) (root : RawRoot) (p other : Program 3),
    ActualRoot root p → TypedFallbackCalibration Ann other →
    ∀ q w r : Nat,
      evaluate (ownRun p other) (q ::ᵥ w ::ᵥ r ::ᵥ nil) = (typedRun Ann root w q w r).toNat

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1
