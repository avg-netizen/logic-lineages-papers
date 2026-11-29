module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelScopeTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target a069c9bdcac8e052a3f7cb2687aedf4c22b9e233a57b421a5d0ec9012fa643ec. Original free hypotheses and renamings retained. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelScopeProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelBoundProofV1
  (exact_OpenStatLowerWitnessFuelBound exact_OpenStatMarkWitnessFuelBound)
open Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelScopeTargetsV2

theorem exact_OpenStatLowerWitnessFuelScope : OpenStatLowerWitnessFuelScope := by
  intro B α Γ binders leaf raw cap fuel source bound observed β j Δ w keep witness
  have src := renameInto source j Δ keep
  rw [statLambdaWrapRename] at src
  have lower := renameInto bound j Δ keep
  rw [orderRename,sucRelabel] at lower
  have actual := renameInto observed j Δ keep
  rw [unaryRename] at actual
  exact exact_OpenStatLowerWitnessFuelBound B β Δ (binders.relabel j) (leaf.relabel j)
    (raw.relabel j) (cap.relabel j) w (fuel.relabel j) witness src lower actual

theorem exact_OpenStatMarkWitnessFuelScope : OpenStatMarkWitnessFuelScope := by
  intro B α Γ binders leaf raw stamp cap fuel source bound stampBound observed β j Δ w keep witness
  have src := renameInto source j Δ keep
  rw [statLambdaWrapRename] at src
  have lower := renameInto bound j Δ keep
  rw [orderRename,sucRelabel] at lower
  have stamp' := renameInto stampBound j Δ keep
  simp only [orderRename,sucRelabel] at stamp'
  have actual := renameInto observed j Δ keep
  rw [unaryRename] at actual
  exact exact_OpenStatMarkWitnessFuelBound B β Δ (binders.relabel j) (leaf.relabel j)
    (raw.relabel j) (stamp.relabel j) (cap.relabel j) w (fuel.relabel j) witness src lower stamp' actual
#print axioms exact_OpenStatLowerWitnessFuelScope
#print axioms exact_OpenStatMarkWitnessFuelScope
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelScopeProofV1
