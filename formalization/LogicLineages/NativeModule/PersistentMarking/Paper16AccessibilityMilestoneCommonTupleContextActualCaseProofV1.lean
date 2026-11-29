module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextActualCaseTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextActualComparisonProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextualCaseProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextActualCaseProofV1
open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator)
open NumberedWindowInternalLiteralPackedLeastOnProof (packedLeastOn)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)
open Paper16AccessibilityMilestoneCommonTupleContextActualCaseTargetsV1
open Paper16AccessibilityMilestoneCommonTupleContextActualComparisonProofV1 (exact_OriginalContextComparisonFromBounded)
open Paper16AccessibilityMilestoneCommonTupleContextualCaseProofV1 (exact_OriginalContextualCaseFromFrames)
attribute [local irreducible] ID1Completion.InternalControlGraph.programGraph

set_option maxHeartbeats 1100000 in
theorem exact_OriginalActualContextualCaseFromBounded : OriginalActualContextualCaseFromBounded := by
  intro S K F Decl DA R TV HV fallback s Pl Tg base V Va H Pex X baseM C Q Base L E cv i
    leaf Qr Ann old Own A c P Co hL hTv hCv hI hRaw decl headers guards ends stable selected roots
    rankEq baseEq extrasEq bounded typing downward installation
  have comparison := exact_OriginalContextComparisonFromBounded S K F Decl DA R TV HV fallback leaf Qr A c P Co
    hL hTv hCv hI hRaw decl headers guards ends stable selected roots rankEq baseEq extrasEq bounded
  let L1 := fullAuxiliaryDecorator (packedLeastOn C E s)
  have primitive : A.least = guardedLeast (headerLeast L1) := by
    have sameL : L = guardedLeast (headerLeast L1) := rfl
    exact hL.trans sameL
  exact exact_OriginalContextualCaseFromFrames S K (sourceWindow K) A c P Co Qr C Q C s L1 leaf Ann
    base base Tg Va Tg (statPairFuel C s K) primitive hRaw typing downward installation comparison

#print axioms exact_OriginalActualContextualCaseFromBounded
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextActualCaseProofV1
