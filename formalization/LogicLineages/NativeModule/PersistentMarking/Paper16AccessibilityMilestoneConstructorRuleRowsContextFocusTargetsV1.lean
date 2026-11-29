module

public import LogicLineages.PersistentMarking.NumberedWindowRawContextAlgorithm
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelope
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch conjunction constantZero)
open InternalEqualityTest (equalityTest)
open List.Vector
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (applyUnary)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowRawContextAlgorithm (focus)

def encodePair : Option (Nat × Nat) → Nat
  | none => 0
  | some (a,b) => pair a b + 1

def bothCells : Program 1 :=
  conjunction (applyUnary cellGood cellHead) (applyUnary cellGood cellTail)

def equalField (p : Program 1) : Program 1 :=
  .composition equalityTest ![applyUnary p cellHead,applyUnary p cellTail]

def pairFields (p : Program 1) : Program 1 :=
  consOf (applyUnary p cellHead) (applyUnary p cellTail)

def skipOne : Program 1 :=
  branch (conjunction bothCells (equalField cellHead)) (constantZero 1) (pairFields cellTail)

def focusedPair : Program 1 :=
  branch (conjunction bothCells (equalField cellTail)) (constantZero 1) (pairFields cellHead)

def pairedPrefix : Program 3 :=
  .recursion (consOf (.projection 0) (.projection 1))
    (.composition skipOne (fun _ => .projection 1))

/-- The two changed raw children on [position,source list,target list].
Every skipped head and the suffix after the position must agree. -/
def contextFocus : Program 3 := .composition focusedPair (fun _ => pairedPrefix)

def ContextFocusCalibration : Prop :=
  ∀ i q r, evaluate contextFocus (i ::ᵥ q ::ᵥ r ::ᵥ nil) = encodePair (focus i q r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1
