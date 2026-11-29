module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPrefixCodeBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target b34951c26a1fab1861ea8ee91e98aae890dfc9c885b7b0af65f8c8fccdd99b59. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelBoundProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (projectionValue programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload lowerPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatFuelTargetsV1 (wrappedWitnessProgram)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1 (exact_OpenStatWrappedFuelCountWeak)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapProofV1 (statWitnessWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneCommonTupleStatWitnessSizeProofV1 (exact_OpenStatWitnessSize)
open Paper16AccessibilityMilestoneCommonTupleStatPrefixCodeBoundsProofV1 (exact_OpenStatPrefixCapBound)
open Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsProofV1
  (exact_OpenLowerWitnessFuelBase exact_OpenMarkWitnessFuelBase)
open Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelBoundTargetsV1
attribute [local irreducible] programGraph

private theorem loopFromActual {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (cap fuel : OTerm α) (held : D B Γ (unary wrappedWitnessProgram fuel cap)) :
    D B Γ (programGraph wrappedFuelLoop fuel ![cap,cap]) := by
  apply compositionRecover wrappedFuelLoop (![.projection 0,.projection 0] : Fin 2 → Program 1)
    fuel ![cap] ![cap,cap] held
  intro i
  exact Fin.cases (projectionValue 0 ![cap])
    (Fin.cases (projectionValue 0 ![cap]) (fun noIndex => Fin.elim0 noIndex)) i

theorem exact_OpenStatWitnessFuelBound : OpenStatWitnessFuelBound := by
  intro B α Γ binders leaf raw cap cert out fuel small witness source termBound observed
  have final := loopFromActual cap fuel observed
  apply programCases wrappedFuelLoop ![binders,cap] (ltF out (suc fuel))
  intro β j Δ intermediate keep computed
  rw [binaryInputsRename] at computed
  rw [orderRename,sucRelabel]
  have certBound := renameInto small j Δ keep
  simp only [orderRename,sucRelabel,rootWitnessTerm,markPayload,packedBody,rawConsRename,zRelabel] at certBound
  have witness' := renameInto witness j Δ keep
  rw [statWitnessWrapRename] at witness'
  have source' := renameInto source j Δ keep
  rw [statLambdaWrapRename] at source'
  have bound' := renameInto termBound j Δ keep
  rw [orderRename,sucRelabel] at bound'
  have final' := renameInto final j Δ keep
  rw [programRename,binaryInputsRename] at final'
  have codeBound := exact_OpenStatPrefixCapBound B β Δ (binders.relabel j) (leaf.relabel j)
    (raw.relabel j) (cap.relabel j) source' bound'
  have first := exact_OpenStatWitnessSize B β Δ (binders.relabel j) (cap.relabel j)
    (cert.relabel j) (out.relabel j) intermediate certBound witness' computed
  have last := exact_OpenStatWrappedFuelCountWeak B β Δ (binders.relabel j) (cap.relabel j)
    (cap.relabel j) intermediate (fuel.relabel j) codeBound computed final'
  exact weakTrans (out.relabel j) intermediate (fuel.relabel j) first last

theorem exact_OpenStatLowerWitnessFuelBound : OpenStatLowerWitnessFuelBound := by
  intro B α Γ binders leaf raw cap out fuel witness source termBound observed
  exact exact_OpenStatWitnessFuelBound B α Γ binders leaf raw cap (rootWitnessTerm lowerPayload) out fuel
    (exact_OpenLowerWitnessFuelBase B α Γ cap) witness source termBound observed

theorem exact_OpenStatMarkWitnessFuelBound : OpenStatMarkWitnessFuelBound := by
  intro B α Γ binders leaf raw stamp cap out fuel witness source termBound stampBound observed
  exact exact_OpenStatWitnessFuelBound B α Γ binders leaf raw cap (rootWitnessTerm (markPayload stamp)) out fuel
    (exact_OpenMarkWitnessFuelBase B α Γ stamp cap stampBound) witness source termBound observed
#print axioms exact_OpenStatWitnessFuelBound
#print axioms exact_OpenStatLowerWitnessFuelBound
#print axioms exact_OpenStatMarkWitnessFuelBound
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessFuelBoundProofV1
