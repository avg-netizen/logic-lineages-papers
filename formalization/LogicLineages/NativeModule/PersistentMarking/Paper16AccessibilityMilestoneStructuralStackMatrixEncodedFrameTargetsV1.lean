module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixDecodedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitTargetsV1

/-! Exact encoded simultaneous bound callback for an ordinary list
of addressed raw terms at one destination. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram
open NumberedWindowSyntax (NTerm NArgs)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (ShiftHitFit)
open Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitTargetsV1 (matrixEntryCode)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound)
open Paper16AccessibilityMilestoneStructuralStackMatrixDecodedTargetsV1 (MatrixEncodedBoundFit)

def encodedEntry (dst : Nat) (q : NTerm) : Nat × Nat × Nat :=
  (dst,encodeTy q.type,encodeTerm q)

def encodedFrameEntries (dst : Nat) (values : NArgs) : Nat :=
  pack (values.toList.map (fun q => matrixEntryCode (encodedEntry dst q)))

def ActualStackMatrixEncodedBoundFit : Prop :=
  ∀ (H : Program 2), ShiftHitFit H → ∀ (dst : Nat) (values : NArgs),
    MatrixEncodedBoundFit (stackMatrixBound H) (encodedFrameEntries dst values) values

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameTargetsV1

