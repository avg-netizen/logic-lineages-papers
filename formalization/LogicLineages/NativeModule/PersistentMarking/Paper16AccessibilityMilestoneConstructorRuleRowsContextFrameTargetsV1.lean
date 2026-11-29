module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch conjunction constantZero)
open List.Vector
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot sameSlot)
open NumberedWindowInternalSparseRawTickTargets (ActualFallback)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)

def frameWitness (tag : Nat) : Program 3 := onRaw (nodeGood (literal 1 tag) 2) 1

def fixedSlots : List Nat → Program 3
  | [] => literal 3 1
  | i::rest => conjunction (sameSlot i) (fixedSlots rest)

def frameFields (tag arity : Nat) (kept : List Nat) : Program 3 :=
  let shape := nodeGood (literal 1 tag) arity
  conjunction (onRaw shape 0) (conjunction (onRaw shape 2) (fixedSlots kept))

def pairedChildren (slot : Nat) : Program 3 :=
  .composition contextFocus ![frameSlot 0 1,frameSlot slot 0,frameSlot slot 2]

def emitChildren : Program 2 :=
  .composition .succ (fun _ : Fin 1 =>
    consOf (.composition cellHead ![.projection 0])
      (consOf (.projection 1) (consOf (.composition cellTail ![.projection 0]) (constantZero 2))))

def childFrame (slot : Nat) : Program 3 :=
  .composition (branch (.projection 0) (constantZero 2) emitChildren)
    ![pairedChildren slot,frameSlot 1 1]

def constructorFrame (tag arity slot : Nat) (kept : List Nat) : Program 3 :=
  branch (frameFields tag arity kept) (constantZero 3) (childFrame slot)

/-- On the three original constructor context tags the new report is
literal. Lambda, auxiliary and malformed witnesses use the old fallback. -/
def withConstructorFrames (other : Program 3) : Program 3 :=
  branch (frameWitness 2)
    (branch (frameWitness 3)
      (branch (frameWitness 4) other (constructorFrame 5 5 4 [0,1,2,3]))
      (constructorFrame 5 5 3 [0,1,2,4]))
    (constructorFrame 4 2 1 [0])

def ConstructorFrameCalibration : Prop :=
  ∀ other : Program 3, ActualFallback other → ActualFallback (withConstructorFrames other)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1
