module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowHeadEnumerationTargets

/-! The executable finite head dispatch reads the original class rank. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRankNumericTargetsV1

open NumberedWindowArithmeticHeadCode (encodeHead)
open NumberedWindowDomain (HeadInWindow)
open NumberedWindowInternalSparsePathEnvelope (run)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headCode headRank)

def PackedHeadRank : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (f : Spine.Head) (x : Nat),
    HeadInWindow S K f → run headCode x = encodeHead f →
    run (headRank S K) x = (Spine.classRank S f).getD 0

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRankNumericTargetsV1
