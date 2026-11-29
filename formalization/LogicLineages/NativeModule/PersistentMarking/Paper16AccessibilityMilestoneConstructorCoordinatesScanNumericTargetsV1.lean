module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelope

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanNumericTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (scanWitness multisetEarlier)
open NumberedWindowInternalSparsePathEnvelope (run)

def ScanSelected : Prop :=
  ∀ (direct : Program 3) (fuel source target witness : Nat),
    witness < fuel → evaluate direct (source ::ᵥ witness ::ᵥ target ::ᵥ nil) = 1 →
    ∃ chosen, evaluate (scanWitness direct) (fuel ::ᵥ source ::ᵥ target ::ᵥ nil) = chosen+1 ∧
      evaluate direct (source ::ᵥ chosen ::ᵥ target ::ᵥ nil) = 1

def NumericMultisetEarlier : Prop :=
  ∀ (direct : Program 3) (bag : Program 1) (fuel : Program 2) (y x witness : Nat),
    witness < evaluate fuel (y ::ᵥ x ::ᵥ nil) →
    evaluate direct (run bag x ::ᵥ witness ::ᵥ run bag y ::ᵥ nil) = 1 →
    evaluate (multisetEarlier direct bag fuel) (y ::ᵥ x ::ᵥ nil) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanNumericTargetsV1
