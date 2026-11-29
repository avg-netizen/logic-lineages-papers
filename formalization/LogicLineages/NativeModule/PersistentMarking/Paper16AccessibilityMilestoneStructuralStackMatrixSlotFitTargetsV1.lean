module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackRawTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundMachineProof

/-! Numerical calibration of the simultaneous bound callback under a binder.
The input stack consists of the original sparse typed address entries. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (pack packNode)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (ShiftHitFit)
open Paper16AccessibilityMilestoneStructuralStackRawTargetsV1 (boundRaw rawValues)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)

/-- Each physical entry stores its type and an addressed least raw term. -/
def matrixEntryCode (entry : Nat × Nat × Nat) : Nat :=
  pair entry.2.1 (packNode 3 [entry.1, entry.2.1, entry.2.2]) + 1

def StackMatrixBoundFitAtPositiveDepth : Prop :=
  ∀ (H : Program 2), ShiftHitFit H →
  ∀ (entries : List (Nat × Nat × Nat)) (depth ty index : Nat), 0 < depth →
    let encoded := pack (entries.map matrixEntryCode)
    evaluate (stackMatrixBound H) (encoded ::ᵥ depth ::ᵥ packNode 1 [ty,index] ::ᵥ nil) =
      boundRaw (rawValues encoded) depth ty index + 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitTargetsV1

