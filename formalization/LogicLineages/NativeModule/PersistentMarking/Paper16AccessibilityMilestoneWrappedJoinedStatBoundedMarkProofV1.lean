module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedMarkTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedLabelCallsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressTransitivityBinderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalFirstHopCoreProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonCoreProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundProofV1

/-! Frozen target SHA-256 970f4488a676557d831b0a56227f0f6fc3e31218d5ce78a7f6a2b91573cc6112. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedMarkProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecSupportProof (consGraphRename)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalAtomicApplicationShapeObjectControlProof (acceptsGraph)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseAddressTransitivityBinderProof (provide suppliedEdgeRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput markPayload)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3 (addressRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1 (StatStepEndpoints)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1 (statWitnessWrap statWitnessWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedLabelCallsProofV1 (exact_OpenStatWrappedLabelCalls)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalOriginalFirstHopCoreProof (exact_OriginalLiteralAddressReport exact_OriginalAddressAtIntro)
open NumberedWindowInternalParameterizedAddressPositive (exact_OriginalAddressAt)
open NumberedWindowInternalSparseAddressSingletonCoreProof (fromCalls)
open NumberedWindowInternalSparsePathEnvelopeTargets (hopCodeTerm edgeCodeTerm rawCons)
open NumberedWindowInternalSparsePositiveFold (positive)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatRowsProofV1 (exact_OpenStatRepeatZero exact_OpenStatRepeatStep)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenSparseConsWeak)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (nonStatRaw statChildPath)
open Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundProofV1 (exact_OpenStatLiteralHopBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedMarkTargetsV2

attribute [local irreducible] programGraph

private theorem consTape {α : Type} (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i

theorem exact_OpenStatBoundedSingleton : OpenStatBoundedSingleton := by
  intro i cv tv middle L B α Γ ctx ty q w r a b H x y cert bound guardedC guardedT calls hop
  let raw := rawWithTarget i cv tv (nonStatRaw middle) L
  have here := fromCalls raw L ctx ty a b q w r calls
  have address := exact_OriginalAddressAtIntro cv tv (positive raw L) x cert y ctx ty a b
    (exact_OriginalLiteralAddressReport ctx ty a) (exact_OriginalLiteralAddressReport ctx ty b)
    guardedC guardedT here
  rw [exact_OriginalAddressAt] at address
  have zero : D B Γ (ltF z (suc z)) := ⟨equalToNext (refl z)⟩
  exact ⟨by rw [acceptsGraph]; exact address,
    exact_OpenStatRepeatStep B α Γ z H z (exact_OpenStatRepeatZero B α Γ H),
    exact_OpenSparseConsWeak B α Γ (hopCodeTerm b q w r) H z z hop zero⟩

set_option maxHeartbeats 870000 in
theorem exact_OpenActualStatWrappedBoundedMark : OpenActualStatWrappedBoundedMark := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path decl headers hMark hLower B α Γ binders binder tail ctx ty head stored stamp bs q r a b cap W goal Hbound
    smallWitness firstBound lastBound parsed typeOK cell left right declared chosen use
  let root := rootWitnessTerm (markPayload stamp)
  apply programCases statWitnessWrap ![binders,root] goal
  intro β j Δ w keep witness
  rw [binaryInputsRename] at witness
  have wrapped : D B Δ (statWitnessWrapGraph w (binders.relabel j) (rootWitnessTerm (markPayload (stamp.relabel j)))) := by
    simpa only [statWitnessWrapGraph,statWitnessWrap,recGraph,consTape,root,rootWitnessTerm,markPayload,
      rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil,zRelabel] using witness
  have frame := renameInto cell j Δ keep
  rw [consGraphRename] at frame
  have cvOK := renameInto parsed j Δ keep
  have tvOK := renameInto typeOK j Δ keep
  have declOK := renameInto declared j Δ keep
  simp only [exchangeImageUnaryRename,zRelabel,sucRelabel] at cvOK tvOK
  rw [exchangeImageUnaryRename] at declOK
  have atLeft := renameInto left j Δ keep
  have atRight := renameInto right j Δ keep
  simp only [statLambdaWrapRename,markInput,labelOutput,rawConsRename,packedBodyRename,numeralRename,
    List.map_cons,List.map_nil,zRelabel] at atLeft atRight
  let c := ctx.relabel j
  let t := ty.relabel j
  let p := a.relabel j
  let u := b.relabel j
  have ends : StatStepEndpoints Q L i B Δ c t (q.relabel j) (r.relabel j) p u :=
    { sourceWindow := by simpa only [windowRename,c,t] using renameInto chosen.sourceWindow j Δ keep
      targetWindow := by simpa only [windowRename,c,t] using renameInto chosen.targetWindow j Δ keep
      sourceLeast := by simpa only [programRename,tripleInputsRename,sucRelabel,c,t,p] using renameInto chosen.sourceLeast j Δ keep
      targetLeast := by simpa only [programRename,tripleInputsRename,sucRelabel,c,t,u] using renameInto chosen.targetLeast j Δ keep
      targetScalar := by simpa only [exchangeImageUnaryRename,sucRelabel,zRelabel,addressRename,c,t,u]
          using renameInto chosen.targetScalar j Δ keep }
  have placed := exact_OpenStatWrappedLabelCalls S K F Decl DA R TV HV fallback origin leaves Hraw
    decl headers hMark hLower B β Δ (binders.relabel j) (binder.relabel j) (tail.relabel j) c t
    (head.relabel j) (stored.relabel j) (stamp.relabel j) (bs.relabel j) z (q.relabel j) w (r.relabel j)
    p u frame cvOK tvOK ends
  have raw := placed.1 declOK atLeft atRight wrapped
  have xBound := renameInto firstBound j Δ keep
  have yBound := renameInto lastBound j Δ keep
  rw [orderRename] at xBound yBound
  let H' := hopCodeTerm (cap.relabel j) (cap.relabel j) (W.relabel j) (cap.relabel j)
  have below := exact_OpenStatLiteralHopBound C Base s B β Δ c t (q.relabel j) w (r.relabel j) u
    (cap.relabel j) (W.relabel j) xBound yBound ends.targetLeast (smallWitness β j Δ w keep wrapped)
  obtain ⟨pathHit,scan,bound⟩ := exact_OpenStatBoundedSingleton i cv TV middle L B β Δ c t
    (q.relabel j) w (r.relabel j) p u H' cvOK tvOK raw below
  exact use β j Δ (singletonCertificate u (q.relabel j) w (r.relabel j)) (rawCons H' z) keep pathHit
    (by simpa only [H',Hbound,hopCodeTerm,edgeCodeTerm,rawConsRename,sucRelabel,zRelabel] using scan) bound

#print axioms exact_OpenStatBoundedSingleton
#print axioms exact_OpenActualStatWrappedBoundedMark

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedMarkProofV1
