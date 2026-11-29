module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatActualBoundedCountdownTargetsV3
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleNumberedStampProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelCallsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatSelectedProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeObjectControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Frozen target SHA-256 21c8dbfda3ced097f97cd14b4a3b5fbed1fdea7f1551e317128cb45bd3d5186e. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatActualBoundedCountdownProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalBetaDivisionSyntaxProof (mulRelabel)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalOriginalOrderSyntaxProof (addRelabel)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalAtomicApplicationShapeObjectControlProof (acceptsGraph)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeEmitterObjectTargets (packedFreeTerm consTerm)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename packedBodyRename rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleNumberedStampProofV1 (exact_OpenNumberedStampWindow)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneStructuralStackExchangePackedCongruenceProofV1 (exact_PackedEndpointCongruence)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownProofV2 (exact_OpenStatBoundedLowerCountdown)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV2 (BoundedLowerOneInScope)
open Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundProofV1 (exact_OpenStatLowerHopBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (exact_StatLambdaWrapRows)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (nonStatRaw)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (lowerPayload)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (hopCodeTerm edgeCodeTerm)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2 (StampLeastInScope LowerOneInScope stampLeast lowerOne)
open Paper16AccessibilityMilestoneWrappedJoinedStatActualBoundedCountdownTargetsV3
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelCallsProofV1 (exact_OpenStatLabelCalls)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1 (StatStepEndpoints)
open Paper16AccessibilityMilestoneWrappedJoinedStatSelectedProofV1 (exact_OpenStatSelectedEndpoint)

attribute [local irreducible] programGraph

private theorem addressRename {α β : Type} (ctx ty a : OTerm α) (j : α → β) :
    (addressTerm ctx ty a).relabel j = addressTerm (ctx.relabel j) (ty.relabel j) (a.relabel j) := by
  simp only [addressTerm,packedFreeTerm,consTerm,pairTerm,addRelabel,mulRelabel,sucRelabel,zRelabel,numeralRename]

private theorem seedRename {α β : Type} (head stored stamp bs es : OTerm α) (j : α → β) :
    (labelOutput head stored stamp bs es).relabel j =
      labelOutput (head.relabel j) (stored.relabel j) (stamp.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [labelOutput,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil]

set_option maxHeartbeats 1300000 in
theorem exact_OpenActualStatBoundedLowerCountdown : OpenActualStatBoundedLowerCountdown := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path decl headers hMark hLower B α Γ ctx ty head stored low high bs es a b cap W goal hopBound
    witnessBound rawBound validCtx validTy finiteTy source smaller first last usePath
  let finite := finiteCodes (sourceWindow K)
  obtain ⟨_,ends,stable,reported⟩ := exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback
  have atStamp (β : Type) (j : α → β) (Δ : List (Formula β)) (stamp : OTerm β)
      (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
      D B Δ (windowAt Q (ctx.relabel j) (ty.relabel j)
        (labelOutput (head.relabel j) (stored.relabel j) stamp (bs.relabel j) (es.relabel j))) := by
    have before := renameInto source j Δ keep
    rw [windowRename,seedRename] at before
    exact exact_OpenNumberedStampWindow S K F Decl DA R TV HV fallback decl headers B β Δ
      (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j) (high.relabel j) stamp
      (bs.relabel j) (es.relabel j) before
  have guards (β : Type) (j : α → β) (Δ : List (Formula β)) (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) :
      D B Δ (unary cv (suc z) (ctx.relabel j)) ∧ D B Δ (unary TV (suc z) (ty.relabel j)) ∧
      D B Δ (literalMembership finite (ty.relabel j)) := by
    have c := renameInto validCtx j Δ keep
    have t := renameInto validTy j Δ keep
    have tc := renameInto finiteTy j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at c t
    simp only [literalMembership,graphRename,numeralRename] at tc
    exact ⟨c,t,tc⟩
  have choose : StampLeastInScope B Γ L ctx ty head stored bs es := by
    intro β j Δ stamp goal keep use
    let q := labelOutput (head.relabel j) (stored.relabel j) stamp (bs.relabel j) (es.relabel j)
    obtain ⟨c,t,tc⟩ := guards β j Δ keep
    apply exact_OpenStatSelectedEndpoint s base Tg V TV baseM cv Base finite ends stable reported
      B β Δ (ctx.relabel j) (ty.relabel j) q goal c t tc (atStamp β j Δ stamp keep)
    intro γ k Ω a stay output _
    exact use γ k Ω a stay (by simpa only [stampLeast,q,seedRename] using output)
  let raw := rawWithTarget i cv TV (nonStatRaw middle) L
  have one : BoundedLowerOneInScope B Γ L raw L ctx ty head stored bs es high hopBound := by
    intro β j Δ stamp src dst goal keep higher lower allowed next
    let c := ctx.relabel j
    let t := ty.relabel j
    let f := head.relabel j
    let st := stored.relabel j
    let baseArgs := bs.relabel j
    let extraArgs := es.relabel j
    let q := labelOutput f st (suc stamp) baseArgs extraArgs
    let r := labelOutput f st stamp baseArgs extraArgs
    obtain ⟨cc,tt,tc⟩ := guards β j Δ keep
    have qWindow := atStamp β j Δ (suc stamp) keep
    have rWindow := atStamp β j Δ stamp keep
    have scalar : D B Δ (unary i (suc z) (addressTerm c t dst)) := by
      apply exact_OpenStatSelectedEndpoint s base Tg V TV baseM cv Base finite ends stable reported
        B β Δ c t r _ cc tt tc rWindow
      intro γ k Ω out stay selected valid
      simp only [unaryRename,sucRelabel,zRelabel,addressRename]
      have exactLeast : D B Δ (programGraph L (suc dst) ![c,t,r]) := lower
      have existing := renameInto exactLeast k Ω stay
      simp only [programRename,tripleInputsRename,sucRelabel] at existing
      have equal := valueUnique L (suc out) (suc (dst.relabel k))
        ![c.relabel k,t.relabel k,r.relabel k] selected existing
      have place := exact_PackedEndpointCongruence B γ Ω 3 [c.relabel k,t.relabel k,out]
        [c.relabel k,t.relabel k,dst.relabel k]
        (.cons ⟨refl _⟩ (.cons ⟨refl _⟩ (.cons (equal.map cancelSuc) .nil)))
      exact inputsTransport i (suc z) ![addressTerm (c.relabel k) (t.relabel k) out]
        ![addressTerm (c.relabel k) (t.relabel k) (dst.relabel k)]
        (fun n => by obtain rfl := Fin.eq_zero n; exact place) valid
    have reports : StatStepEndpoints Q L i B Δ c t q r src dst :=
      ⟨qWindow,rWindow,higher,lower,scalar⟩
    let w := rootWitnessTerm (α := β) lowerPayload
    have chosen := (exact_OpenStatLabelCalls S K F Decl DA R TV HV fallback origin leaves Hraw decl headers
      hMark hLower B β Δ c t f st stamp baseArgs extraArgs src dst cc tt).2 reports
    have bound := renameInto rawBound j Δ keep
    simp only [orderRename,seedRename] at bound
    have witness := renameInto witnessBound j Δ keep
    simp only [orderRename,sucRelabel,rootWitnessTerm,lowerPayload,rawConsRename,zRelabel] at witness
    let hi := high.relabel j
    let top := labelOutput f st hi baseArgs extraArgs
    have below := exact_OpenStatLowerHopBound C Base s B β Δ z c t f st stamp hi baseArgs extraArgs q w r
      top src dst (cap.relabel j) (W.relabel j) allowed bound
      ((exact_StatLambdaWrapRows B β Δ).1 q) ((exact_StatLambdaWrapRows B β Δ).1 r)
      ((exact_StatLambdaWrapRows B β Δ).1 top) higher lower witness
    have result := next β id Δ q w r (by intro φ mem; simpa only [renameIdentity] using mem)
      (by simpa only [c,t,Term.relabel_id] using chosen)
      (by simpa only [hopBound,hopCodeTerm,edgeCodeTerm,rawConsRename,zRelabel,sucRelabel,Term.relabel_id] using below)
    simpa only [renameIdentity] using result
  exact exact_OpenStatBoundedLowerCountdown i cv TV middle L L B α Γ ctx ty head stored bs es low high a b
    hopBound goal choose one validCtx validTy smaller first last usePath

#print axioms exact_OpenActualStatBoundedLowerCountdown

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatActualBoundedCountdownProofV1
