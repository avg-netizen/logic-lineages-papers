module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedSlotAddressTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (typedChildAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)

/-- The Select tape's literal type-directed slot, using the exact same
guarded least as the constructor argument bags. -/
def ExactConstructorTypedChild : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (W L : Program 3) (τ : Ty) (q : NTerm),
    DecisionSourceUniverse.Closed K → InWindow S K (finiteC Γ) τ q →
    ActualPackedWindow (fixed S K) W → ActualLeastCalibration (fixed S K) L →
    slot S K Γ q = some
      (evaluate (typedChildAddress (guardedChildLeast W L) (encodeTy τ))
        (pack (Γ.map encodeTy) ::ᵥ encodeTerm q ::ᵥ nil))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedSlotAddressTargetsV1
