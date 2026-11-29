module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowFieldAlgorithm

/-! The actual matrix cursor consumes the front stack and records leftover index. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericTargetsV1

open ID1Completion.InternalNumericIteration (repeatProgram)
open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowPairAlgorithm (pair)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)

def cursorCode (remaining excess : Nat) : Nat := pair remaining excess + 1

def StackMatrixCursorIteration : Prop :=
  ∀ (entries : List Nat) (excess count : Nat),
    evaluate (repeatProgram cursorStep) (count ::ᵥ cursorCode (pack entries) excess ::ᵥ nil) =
      cursorCode (pack (entries.drop count)) (excess + (count - entries.length))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericTargetsV1
