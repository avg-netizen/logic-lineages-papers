module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectedHeadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedMemoScratchProofV1

/-! Frozen target SHA-256 `448871ebb1ae4d15c8520a544e874de2b3995a5aac3883ce211c8805f2a77523`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectedHeadProofV1

open Paper16AccessibilityMilestoneSharedExchangeInstHeadProofV1 (exact_OpenOriginalInstHeadUnderScratchStable)
open Paper16AccessibilityMilestoneSharedExchangeSelectedHeadTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedMemoScratchProofV1 (exact_CommonConstructorScratchRows)

theorem exact_OpenOriginalInstHead : OpenOriginalInstHead := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base E L cv i
    decl headers A c scalar least ctx type shapes typing
  have scratch := (exact_CommonConstructorScratchRows S K F Decl DA R TV HV fallback decl headers).2
  exact exact_OpenOriginalInstHeadUnderScratchStable S K F Decl DA R TV HV fallback
    decl headers A c scalar least ctx type shapes typing scratch

#print axioms exact_OpenOriginalInstHead

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectedHeadProofV1
