module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepCommonRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepRawCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepInstallationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepDispatchProofV1

/-! Proof of `ConstructorStepOnCommonRaw` (Fable G, 28 November 2026): composition of the four
gated packets RAW-CASES, INSTALLATION, EXT and DISPATCH. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepCommonRawProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open Paper16AccessibilityMilestoneConstructorStepCommonRawTargetsV1
open Paper16AccessibilityMilestoneConstructorStepDispatchProofV1 (exact_RawDispatchOnTypedLoop)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtIsFiveRootRaw)
open Paper16AccessibilityMilestoneConstructorStepInstallationProofV1 (exact_SelectedConstructorsInstallation)
open Paper16AccessibilityMilestoneConstructorStepRawCasesProofV1 (exact_ConstructorStepOnInstalledRaw)

theorem exact_ConstructorStepOnCommonRaw : ConstructorStepOnCommonRaw := by
  intro S K W A L₀ U₀ c win P slotGuard C₀ extrasFuel C s Vb U leaves Ann rawBase base rawT V T
    joined shape closed typing downward headEq argumentEq rawEq headCell abstraction bottom
    contextual
  have rawFive := rawEq.trans (exact_ExtIsFiveRootRaw S K W A C₀ slotGuard _ _).symm
  have eqs := exact_SelectedConstructorsInstallation S K W A P C₀ slotGuard extrasFuel _
    headEq argumentEq rawFive
  have dispatch := exact_RawDispatchOnTypedLoop S K W A c P
    (commonConstructors A slotGuard C₀ extrasFuel) C₀ slotGuard _ C s Vb U leaves Ann rawBase base
    rawT V T rawEq headCell
  exact exact_ConstructorStepOnInstalledRaw S K W A L₀ U₀ c win P _ C₀ slotGuard _ extrasFuel
    joined shape closed typing downward eqs dispatch abstraction bottom contextual

#print axioms exact_ConstructorStepOnCommonRaw

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepCommonRawProofV1
