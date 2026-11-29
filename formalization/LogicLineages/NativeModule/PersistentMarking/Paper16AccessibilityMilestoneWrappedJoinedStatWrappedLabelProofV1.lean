module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedLabelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelOwnProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatOwnSingletonProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessNonrootProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedOwnProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapLeafProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrapLeafSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Frozen target SHA-256 5a502817a7e00c088efaa9e2df2b81795362ca53a09ec81875937d4adb59d1af. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedLabelProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraph (programGraph)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralAtomicTickNumericProof (atomicRoot)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput markPayload lowerPayload)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryRename)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelOwnProofV1 (exact_OpenStatLabelOwn)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatOwnSingletonProofV1 (exact_OpenStatOwnSingleton)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessNonrootProofV1 (exact_OpenStatWitnessNonroot)
open Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1 (statWitnessWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedOwnProofV1 (exact_OpenStatWrappedOwnRun)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrapLeafSyntaxProofV1 (leafCases)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrapLeafProofV1 (exact_OpenStatWrappedLeafWindows)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedLabelTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 1000000 in
theorem exact_OpenStatWrappedLabelSingletons : OpenStatWrappedLabelSingletons := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i
    Qc leaf old middle path decl headers hMark hLower B α Γ binders binder tail ctx ty head stored stamp bs es
    q w r a b mq mr mw lq lr lw cell parsed typeOK selected
  let Ann := annType F Decl
  let other := headOther (typedConstructorFrames Ann)
  let P := atomicRoot (root (leafAtAuxiliary leaf))
  let O := ownRun P (fullLambdaFallback other)
  have lifted (leafQ leafW leafR : OTerm α)
      (left : D B Γ (statLambdaWrapGraph q binders leafQ))
      (right : D B Γ (statLambdaWrapGraph r binders leafR))
      (witness : D B Γ (statWitnessWrapGraph w binders leafW))
      (child : D B Γ (programGraph O (suc z) ![leafQ,leafW,leafR])) :
      D B Γ (programGraph path (suc z) ![addressTerm ctx ty a,singletonCertificate b q w r,addressTerm ctx ty b]) := by
    have nonroot := exact_OpenStatWitnessNonroot B α Γ binders binder tail w leafW q r cell witness
    have own := exact_OpenStatWrappedOwnRun P other B α Γ
      binders q w r leafQ leafW leafR left witness right child
    exact exact_OpenStatOwnSingleton S K s base Tg V TV baseM cv i leaf other C Q L Hraw Qc
      B α Γ ctx ty q w r a b parsed typeOK selected nonroot own
  constructor
  · intro declaration left right witness
    refine lifted mq mw mr left right witness ?_
    have leafTyped := exact_OpenStatWrappedLeafWindows S K F Decl DA R TV HV fallback decl headers
      B α Γ binders ctx ty q r mq mr parsed left right selected.sourceWindow selected.targetWindow
    apply leafCases Q cv mq mr (programGraph O (suc z) ![mq,mw,mr]) leafTyped
    intro β j Δ sc st keep ends
    have declared := renameInto declaration j Δ keep
    rw [exchangeImageUnaryRename] at declared
    have ready := exact_OpenStatLabelOwn s base Tg V TV baseM Ann Decl U origin leaves hMark hLower
      B β Δ sc st (head.relabel j) (stored.relabel j) (stamp.relabel j) (bs.relabel j) (es.relabel j)
    have leftQ := andL (andR ends)
    have rightQ := andR (andR ends)
    simp only [mq,mr,markInput,labelOutput,rawConsRename,packedBodyRename,numeralRename,
      List.map_cons,List.map_nil,zRelabel] at leftQ rightQ
    have got := ready.1 declared leftQ rightQ
    simpa only [programRename,tripleInputsRename,sucRelabel,zRelabel,mq,mw,mr,
      markInput,labelOutput,rootWitnessTerm,markPayload,rawConsRename,packedBodyRename,numeralRename,
      List.map_cons,List.map_nil] using got
  · intro left right witness
    refine lifted lq lw lr left right witness ?_
    have leafTyped := exact_OpenStatWrappedLeafWindows S K F Decl DA R TV HV fallback decl headers
      B α Γ binders ctx ty q r lq lr parsed left right selected.sourceWindow selected.targetWindow
    apply leafCases Q cv lq lr (programGraph O (suc z) ![lq,lw,lr]) leafTyped
    intro β j Δ sc st _ ends
    have ready := exact_OpenStatLabelOwn s base Tg V TV baseM Ann Decl U origin leaves hMark hLower
      B β Δ sc st (head.relabel j) (stored.relabel j) (stamp.relabel j) (bs.relabel j) (es.relabel j)
    have leftQ := andL (andR ends)
    have rightQ := andR (andR ends)
    simp only [lq,lr,labelOutput,rawConsRename,packedBodyRename,numeralRename,
      List.map_cons,List.map_nil,sucRelabel] at leftQ rightQ
    have got := ready.2 leftQ rightQ
    simpa only [programRename,tripleInputsRename,sucRelabel,zRelabel,lq,lw,lr,
      labelOutput,rootWitnessTerm,lowerPayload,rawConsRename,packedBodyRename,numeralRename,
      List.map_cons,List.map_nil] using got

#print axioms exact_OpenStatWrappedLabelSingletons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedLabelProofV1
