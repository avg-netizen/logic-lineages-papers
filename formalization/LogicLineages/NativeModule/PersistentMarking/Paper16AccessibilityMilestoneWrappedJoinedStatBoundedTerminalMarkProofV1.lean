module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedMarkProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelCallsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLeafBoundProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingSumBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! Frozen target 8729c596. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalMarkProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPairingSumBoundsArithmeticProof (successorWeak)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalQuotientComparisonProof (zeroLessSuccessor)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseScalarEdge (windowTape)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput markPayload)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedMarkTargetsV2 (MarkWitnessBoundInScope)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedMarkProofV1
  (exact_OpenStatBoundedSingleton exact_OpenActualStatWrappedBoundedMark)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPeelReplayTargetsV3 (BoundedStatTape)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalTargetsV3
open Paper16AccessibilityMilestoneWrappedJoinedStatHopBoundProofV1 (exact_OpenStatLiteralHopBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelCallsProofV1 (exact_OpenStatLabelCalls)
open Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1 (StatStepEndpoints)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLeafBoundProofV1 (exact_OpenStatStampCapBound)

attribute [local irreducible] programGraph

set_option maxHeartbeats 1300000 in
theorem exact_OpenActualStatBoundedTerminalMark : OpenActualStatBoundedTerminalMark := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i
    Qc leaf old middle path decl headers mark lower B α Γ binders ctx ty f stored stamp bs q r a b cap W goal Hbound
    budget sourceBound targetBound parsed typed _ endpoints left right declared use
  have stampBound := exact_OpenStatStampCapBound B α Γ binders f stored stamp bs z r cap right targetBound
  have finish (β : Type) (j : α → β) (Δ : List (Formula β)) (cert bound : OTerm β)
      (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
      (accepted : D B Δ (accepts path (addressTerm (ctx.relabel j) (ty.relabel j) (a.relabel j))
        cert (addressTerm (ctx.relabel j) (ty.relabel j) (b.relabel j))))
      (scan : D B Δ (programGraph statRepeat bound ![suc z,Hbound.relabel j]))
      (bounded : D B Δ (ltF cert (suc bound))) : D B Δ (goal.relabel j) := by
    have one : D B Δ (ltF z (suc (cap.relabel j))) := ⟨zeroLessSuccessor _⟩
    exact use β j Δ (suc z) cert bound keep ⟨accepted,scan,bounded,successorWeak z (cap.relabel j) one⟩
  apply binderCases binders goal
  · let P := eqn binders z
    let G := P :: Γ
    let src := markInput f bs
    let dst := labelOutput f stored stamp bs z
    let w := rootWitnessTerm (markPayload stamp)
    have nil : D B G (eqn binders z) := hyp
    have leftEq := nilShape binders q src nil (wk left)
    have rightEq := nilShape binders r dst nil (wk right)
    have orig : StatStepEndpoints Q L i B G ctx ty src dst a b :=
      { sourceWindow := by
          unfold windowAt windowTape
          exact moveGraph Q (suc z) ctx ty q src leftEq (wk endpoints.sourceWindow)
        targetWindow := by
          unfold windowAt windowTape
          exact moveGraph Q (suc z) ctx ty r dst rightEq (wk endpoints.targetWindow)
        sourceLeast := moveGraph L (suc a) ctx ty q src leftEq (wk endpoints.sourceLeast)
        targetLeast := moveGraph L (suc b) ctx ty r dst rightEq (wk endpoints.targetLeast)
        targetScalar := wk endpoints.targetScalar }
    have kept (g : Formula α) (hg : g ∈ Γ) : g.relabel id ∈ G := by
      simpa only [renameIdentity] using (List.mem_cons_of_mem P hg)
    have wBound : D B G (ltF w (suc W)) := by
      have got := budget.mark α id G stamp w kept
        (by simpa only [Term.relabel_id] using (show D B G (ltF stamp cap) from wk stampBound))
        (by simpa only [Term.relabel_id] using nilWitness binders w nil)
      simpa only [Term.relabel_id] using got
    have first : D B G (ltF src cap) := by
      obtain ⟨e⟩ := leftEq
      obtain ⟨lt⟩ := (show D B G (ltF q cap) from wk sourceBound)
      exact ⟨orderLeft cap e lt⟩
    have last : D B G (ltF dst cap) := by
      obtain ⟨e⟩ := rightEq
      obtain ⟨lt⟩ := (show D B G (ltF r cap) from wk targetBound)
      exact ⟨orderLeft cap e lt⟩
    have calls := (exact_OpenStatLabelCalls S K F Decl DA R TV HV fallback origin leaves Hraw decl headers mark lower
      B α G ctx ty f stored stamp bs z a b (wk parsed) (wk typed)).1 (wk declared) orig
    have hop := exact_OpenStatLiteralHopBound C Base s B α G ctx ty src w dst b cap W first last orig.targetLeast wBound
    obtain ⟨acc,scan,less⟩ := exact_OpenStatBoundedSingleton i cv TV middle L B α G ctx ty src w dst a b Hbound
      (wk parsed) (wk typed) calls hop
    have result := finish α id G (singletonCertificate b src w dst) (rawCons Hbound z) kept
      (by simpa only [Term.relabel_id] using acc)
      (by simpa only [Term.relabel_id] using scan) less
    simpa only [renameIdentity] using result
  · intro β j Δ d tail keep cell
    have parsed' := renameInto parsed j Δ keep
    have typed' := renameInto typed j Δ keep
    have declared' := renameInto declared j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at parsed' typed' declared'
    have original := moveEnds Q L i ctx ty q r a b j Δ keep endpoints
    have l := renameInto left j Δ keep
    have r' := renameInto right j Δ keep
    simp only [statLambdaWrapRename,markInput,labelOutput,rawConsRename,packedBodyRename,numeralRename,
      List.map_cons,List.map_nil,zRelabel] at l r'
    have source := renameInto sourceBound j Δ keep
    have target := renameInto targetBound j Δ keep
    rw [orderRename] at source target
    have fits : MarkWitnessBoundInScope B Δ (binders.relabel j) (stamp.relabel j) (W.relabel j) := by
      intro γ k Ω w stay actual
      let ren := k ∘ j
      have kept := keepTwo keep stay
      have ready := renameInto stampBound ren Ω kept
      rw [orderRename] at ready
      have bound := budget.mark γ ren Ω (stamp.relabel ren) w kept ready
        (by simpa only [ren,Term.relabel_relabel] using actual)
      simpa only [ren,Term.relabel_relabel] using bound
    apply exact_OpenActualStatWrappedBoundedMark S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers mark lower B β Δ (binders.relabel j) d tail (ctx.relabel j) (ty.relabel j)
      (f.relabel j) (stored.relabel j) (stamp.relabel j) (bs.relabel j)
      (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) (cap.relabel j) (W.relabel j) (goal.relabel j)
      fits source target parsed' typed' cell l r' declared' original
    intro γ k Ω cert bound stay acc scan less
    let ren := k ∘ j
    have got := finish γ ren Ω cert bound (keepTwo keep stay)
      (by simpa only [ren,Term.relabel_relabel] using acc)
      (by simpa only [Hbound,hopRename,ren,Term.relabel_relabel] using scan) less
    simpa only [ren,formulaRelabelComposition] using got

#print axioms exact_OpenActualStatBoundedTerminalMark

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalMarkProofV1
