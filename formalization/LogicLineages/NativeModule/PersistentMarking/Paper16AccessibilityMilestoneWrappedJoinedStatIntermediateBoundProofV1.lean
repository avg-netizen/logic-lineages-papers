module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatIntermediateBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof

/-! Frozen target 231f8953. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatIntermediateBoundProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenPackedNodeWeak)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneRawDepthChildProofV1 (exact_FilteredLeastRawBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatIntermediateBoundTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatWrapOrderProofV1 (exact_OpenStatLambdaWrapWeak)

theorem exact_OpenStatIntermediateBound : OpenStatIntermediateBound := by
  intro C Base s B α Γ bs ctx ty head stored stamp high args extras q original dst cap ordered sourceBound
    candidate source selected
  have raw := exact_OpenPackedNodeWeak 5 B α Γ [head,stored,stamp,args,extras]
    [head,stored,high,args,extras] (.cons ⟨equalToNext (refl head)⟩
      (.cons ⟨equalToNext (refl stored)⟩ (.cons ordered
        (.cons ⟨equalToNext (refl args)⟩ (.cons ⟨equalToNext (refl extras)⟩ .nil)))))
  have weak := exact_OpenStatLambdaWrapWeak B α Γ bs
    (labelOutput head stored stamp args extras) (labelOutput head stored high args extras)
    q original raw candidate source
  have bound := weakStrictTrans q original cap weak sourceBound
  have key := exact_FilteredLeastRawBound C Base s B α Γ ctx ty q dst selected
  exact ⟨bound,weakStrictTrans dst q cap key bound⟩

#print axioms exact_OpenStatIntermediateBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatIntermediateBoundProofV1
