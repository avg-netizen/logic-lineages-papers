module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericTargetsV1

/-! The selected numeric constructor bag realizes the inherited slot
multiset on its original source argument sequence. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSourceBagTargetsV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeArgs)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (Slots)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowScalarAlgorithm (scalar)
open NumberedWindowSyntax (NArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)

def ConstructorBagRepresentsSlots : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (args : NArgs) (extras : Bool)
    (i : Program 1) (W L : Program 3) (x : Nat),
    DecisionSourceUniverse.Closed K →
    (∀ q ∈ args.toList, InWindow S K (finiteC Γ) q.type q) →
    ScalarFit i (scalar (fixed S K)) →
    ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    evaluate rawContext (x ::ᵥ nil) = pack (Γ.map encodeTy) →
    evaluate (if extras then extraSlots else baseSlots) (x ::ᵥ nil) = encodeArgs args →
    ∃ codes, Slots S K Γ args codes ∧
      let addresses := codes.insertionSort (· ≤ ·)
      evaluate (scratchBag i (guardedChildLeast W L) (K.map encodeTy) extras)
        (x ::ᵥ nil) = numbersNumber addresses ∧
      evaluate (coordinateBag i (guardedChildLeast W L) (K.map encodeTy) extras)
        (x ::ᵥ nil) = pack addresses

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSourceBagTargetsV1
