module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatIntermediateBoundProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! Frozen target 4a78ce53. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor strictWeakTrans)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (edgeCodeTerm)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenPackedNodeWeak)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_FilteredLeastRawBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatIntermediateBoundProofV1 (exact_OpenStatIntermediateBound)

theorem exact_OpenStatLiteralHopBound : OpenStatLiteralHopBound := by
  intro C Base s B α Γ ctx ty q w r dst cap W first last selected witness
  have key := exact_FilteredLeastRawBound C Base s B α Γ ctx ty r dst selected
  have dstBound := weakStrictTrans dst r cap key last
  have edge : D B Γ (ltF (edgeCodeTerm q w r) (suc (edgeCodeTerm cap W cap))) :=
    exact_OpenPackedNodeWeak 1 B α Γ [q,r,w] [cap,cap,W]
      (.cons (rightSuccessor q cap first) (.cons (rightSuccessor r cap last) (.cons witness .nil)))
  exact exact_OpenPackedNodeWeak 2 B α Γ [dst,edgeCodeTerm q w r] [cap,edgeCodeTerm cap W cap]
    (.cons (rightSuccessor dst cap dstBound) (.cons edge .nil))

theorem exact_OpenStatLowerHopBound : OpenStatLowerHopBound := by
  intro C Base s B α Γ binders ctx ty head stored stamp high bs es q w r original src dst cap W
    later top first last source firstLeast lastLeast witness
  have small : D B Γ (ltF stamp (suc high)) :=
    rightSuccessor stamp high (strictWeakTrans stamp (suc stamp) high ⟨equalToNext (refl stamp)⟩ later)
  have fromBound := exact_OpenStatIntermediateBound C Base s B α Γ binders ctx ty head stored (suc stamp)
    high bs es q original src cap later top first source firstLeast
  have toBound := exact_OpenStatIntermediateBound C Base s B α Γ binders ctx ty head stored stamp
    high bs es r original dst cap small top last source lastLeast
  exact exact_OpenStatLiteralHopBound C Base s B α Γ ctx ty q w r dst cap W fromBound.1 toBound.1 lastLeast witness

#print axioms exact_OpenStatLiteralHopBound
#print axioms exact_OpenStatLowerHopBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundProofV1
