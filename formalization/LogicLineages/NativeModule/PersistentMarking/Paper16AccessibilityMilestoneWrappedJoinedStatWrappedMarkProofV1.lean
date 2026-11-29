module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedMarkTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedLabelProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressTransitivityBinderProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Frozen target SHA-256 a8aff137db3ac1052684862394db84fa122007f33155eaf121deb5573085798a. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedMarkProofV1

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
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedLabelProofV1 (exact_OpenStatWrappedLabelSingletons)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedMarkTargetsV1

attribute [local irreducible] programGraph

private theorem consTape {α : Type} (a b : OTerm α) :
    (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → OTerm α) = ![a,b] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) i

set_option maxHeartbeats 870000 in
theorem exact_OpenActualStatWrappedMark : OpenActualStatWrappedMark := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path decl headers hMark hLower B α Γ binders binder tail ctx ty head stored stamp bs q r a b
    parsed typeOK cell left right declared chosen
  let root := rootWitnessTerm (markPayload stamp)
  apply programCases statWitnessWrap ![binders,root] _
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
  have placed := exact_OpenStatWrappedLabelSingletons S K F Decl DA R TV HV fallback origin leaves Hraw
    decl headers hMark hLower B β Δ (binders.relabel j) (binder.relabel j) (tail.relabel j) c t
    (head.relabel j) (stored.relabel j) (stamp.relabel j) (bs.relabel j) z (q.relabel j) w (r.relabel j)
    p u frame cvOK tvOK ends
  have result : D B Δ (programGraph path (suc z) ![addressTerm c t p,
      singletonCertificate u (q.relabel j) w (r.relabel j),addressTerm c t u]) :=
    placed.1 declOK atLeft atRight wrapped
  rw [← acceptsGraph] at result
  rw [suppliedEdgeRename,addressRename,addressRename]
  exact provide path _ _ _ result

#print axioms exact_OpenActualStatWrappedMark

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedMarkProofV1
