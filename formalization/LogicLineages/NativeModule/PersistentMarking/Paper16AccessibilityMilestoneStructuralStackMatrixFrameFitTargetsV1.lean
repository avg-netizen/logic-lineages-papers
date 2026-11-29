module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameTargetsV2

/-! Actual raw and cursor programs on the original encoded terms. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameFitTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedWindowSyntax (NArgs NTerm substitute)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (ShiftHitFit)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixFrameTargetsV2 (stackMatrixFrameSeed)
open Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameTargetsV2 (encodedFrameEntries)

def EncodedMatrixFrameFit : Prop :=
  ∀ (H : Program 2), ShiftHitFit H → ∀ (dst : Nat) (values : NArgs) (q : NTerm),
    evaluate (stackMatrixFrameSeed H) (encodedFrameEntries dst values ::ᵥ encodeTerm q ::ᵥ nil) =
      encodeTerm (substitute values 0 q)

def EncodedMatrixCursorFit : Prop :=
  ∀ (H : Program 2), ShiftHitFit H → ∀ (dst : Nat) (values : NArgs) (q : NTerm),
    evaluate (cursorSeed (stackMatrixFrameSeed H)) (encodedFrameEntries dst values ::ᵥ encodeTerm q ::ᵥ nil) =
      encodeTerm (substitute values 0 q)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixFrameFitTargetsV1
