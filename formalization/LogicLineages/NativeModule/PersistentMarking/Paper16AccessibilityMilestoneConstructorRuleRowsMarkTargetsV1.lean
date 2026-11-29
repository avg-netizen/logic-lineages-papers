module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedValidityTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanDefinitions

/-! Explicit source/target projections at the ordinary marking and finite
lowering leaves. The tests are on the original raw root tape and keep the
original leaf's all-input calibration. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowCopyAlgorithm (Entries)
open NumberedWindowRootDispatchAlgorithm (fixed)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw frameSlot sameSlot)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)

def equalSlot (p q : Program 3) : Program 3 := .composition equalityTest ![p,q]

def markSource : Program 3 := onRaw (header 4 2) 0
def numberedSource : Program 3 := onRaw (header 5 5) 0
def numberedTarget : Program 3 := onRaw (header 5 5) 2
def markBase : Program 3 := equalSlot (frameSlot 1 0) (frameSlot 3 2)
def markLabel : Program 3 := equalSlot (frameSlot 0 1) (frameSlot 2 2)
def markExtras : Program 3 := equalSlot (frameSlot 4 2) (constantZero 3)
def lowerLabel : Program 3 := .composition ltTest ![frameSlot 2 2,frameSlot 2 0]

def markChecks : Program 3 :=
  conjunction markSource (conjunction numberedTarget
    (conjunction (sameSlot 0) (conjunction markBase (conjunction markLabel markExtras))))

def lowerChecks : Program 3 :=
  conjunction numberedSource (conjunction numberedTarget
    (conjunction (sameSlot 0) (conjunction (sameSlot 1)
      (conjunction (sameSlot 3) (conjunction (sameSlot 4) lowerLabel)))))

def labelFrontLeaf (leaves : Nat → Program 3) (tag : Nat) : Program 3 :=
  if tag = 0 then conjunction (leaves tag) markChecks
  else if tag = 1 then conjunction (leaves tag) lowerChecks
  else leaves tag

def LabelFrontLeafFit : Prop :=
  ∀ (entries : Entries) (heads : List Nat) (leaves : Nat → Program 3),
    LeafFit (fixed entries heads) leaves →
    LeafFit (fixed entries heads) (labelFrontLeaf leaves)

structure MarkReport (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (tape : Fin 3 → OTerm α) : Prop where
  source : D B Γ (bit markSource tape)
  target : D B Γ (bit numberedTarget tape)
  head : D B Γ (bit (sameSlot 0) tape)
  base : D B Γ (bit markBase tape)
  label : D B Γ (bit markLabel tape)
  extras : D B Γ (bit markExtras tape)

structure LowerReport (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (tape : Fin 3 → OTerm α) : Prop where
  source : D B Γ (bit numberedSource tape)
  target : D B Γ (bit numberedTarget tape)
  head : D B Γ (bit (sameSlot 0) tape)
  type : D B Γ (bit (sameSlot 1) tape)
  base : D B Γ (bit (sameSlot 3) tape)
  extras : D B Γ (bit (sameSlot 4) tape)
  label : D B Γ (bit lowerLabel tape)

def OpenMarkLowerFront : Prop :=
  ∀ (leaves : Nat → Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r : OTerm α) (head : Nat), head = 4 ∨ head = 5 →
    D B Γ (unary cellHead (numeral head) q) →
    let tape := ![q,w,r]
    (D B Γ (bit (headFrontLeaf (labelFrontLeaf leaves) 0) tape) →
      D B Γ (bit (leaves 0) tape) ∧ MarkReport B Γ tape) ∧
    (D B Γ (bit (headFrontLeaf (labelFrontLeaf leaves) 1) tape) →
      D B Γ (bit (leaves 1) tape) ∧ LowerReport B Γ tape)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1
