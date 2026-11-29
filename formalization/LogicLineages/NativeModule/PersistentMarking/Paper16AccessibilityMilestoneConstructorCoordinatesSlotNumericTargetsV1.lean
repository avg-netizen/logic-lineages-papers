module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowConstructorArgumentAddresses
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathAdvanceTargets

/-! Calibration of the actual selected constructor slot against the
previously fixed semantic address of that original child. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericTargetsV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (childAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)

def SlotSelectionOnWindow : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (W L : Program 3) (q : NTerm),
    DecisionSourceUniverse.Closed K →
    InWindow S K (finiteC Γ) q.type q →
    ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    ∃ address, slot S K Γ q = some address ∧
      evaluate (childAddress (guardedChildLeast W L) (K.map encodeTy))
        (pack (Γ.map encodeTy) ::ᵥ encodeTerm q ::ᵥ nil) = address

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericTargetsV1
