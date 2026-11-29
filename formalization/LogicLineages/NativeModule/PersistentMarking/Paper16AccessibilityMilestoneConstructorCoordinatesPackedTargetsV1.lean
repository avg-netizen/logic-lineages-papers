module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowAtomicPositiveTargets

/-! Exact numeric reads of the original address and its constructor fields. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedTargetsV1

open NumberedWindowAtomicPositiveTargets (packedAddress)
open NumberedWindowFieldAlgorithm (packNode)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open NumberedWindowInternalSparsePathEnvelope (run)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (baseSlots extraSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
  (headCode ordinaryHeader numberedHeader finiteLabelValue)

def PackedOrdinaryCoordinates : Prop :=
  ∀ (c t f bs : Nat), let x := packedAddress c t (packNode 4 [f,bs])
    run rawContext x = c ∧ run headCode x = f ∧
    run ordinaryHeader x = 1 ∧ run numberedHeader x = 0 ∧
    run baseSlots x = bs ∧ run extraSlots x = 0

def PackedNumberedCoordinates : Prop :=
  ∀ (c t f k bs es : Nat), let x := packedAddress c t (packNode 5 [f,t,k,bs,es])
    run rawContext x = c ∧ run headCode x = f ∧
    run ordinaryHeader x = 0 ∧ run numberedHeader x = 1 ∧ run finiteLabelValue x = k ∧
    run baseSlots x = bs ∧ run extraSlots x = es

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedTargetsV1
