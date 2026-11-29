module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatActualBoundedCountdownProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLeafBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWrappedBoundedCountdownProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksSubstitutionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

/-! Frozen target 8729c596. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalLowerProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalFiniteBlocksSubstitutionProof (renameIdentity)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor orderLeft)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel zRelabel)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseScalarEdge (windowTape)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput lowerPayload)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (hyp wk)
open Paper16AccessibilityMilestoneWrappedJoinedStatActualBoundedCountdownProofV1 (exact_OpenActualStatBoundedLowerCountdown)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPeelReplayTargetsV3 (BoundedStatTape)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalTargetsV3
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatLeafBoundProofV1
  (exact_OpenStatStampCapBound exact_OpenStatPositiveGapBound)
open Paper16AccessibilityMilestoneWrappedJoinedStatWrappedBoundedCountdownProofV1 (exact_OpenActualStatWrappedBoundedLowerCountdown)

attribute [local irreducible] programGraph

set_option maxHeartbeats 1300000 in
theorem exact_OpenActualStatBoundedTerminalLower : OpenActualStatBoundedTerminalLower := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i
    Qc leaf old middle path decl headers mark lower B α Γ binders ctx ty f stored low high bs es q r a b cap W goal Hbound
    budget sourceBound targetBound parsed typed finite endpoints left right strict use
  have highBound := exact_OpenStatStampCapBound B α Γ binders f stored high bs es q cap left sourceBound
  have finish (β : Type) (j : α → β) (Δ : List (Formula β)) (extra cert bound : OTerm β)
      (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ)
      (eq : D B Δ (eqn (high.relabel j) (add (low.relabel j) (suc extra))))
      (accepted : D B Δ (accepts path (addressTerm (ctx.relabel j) (ty.relabel j) (a.relabel j))
        cert (addressTerm (ctx.relabel j) (ty.relabel j) (b.relabel j))))
      (scan : D B Δ (programGraph statRepeat bound ![suc extra,Hbound.relabel j]))
      (bounded : D B Δ (ltF cert (suc bound))) : D B Δ (goal.relabel j) := by
    have current := renameInto highBound j Δ keep
    rw [orderRename] at current
    have count := exact_OpenStatPositiveGapBound B β Δ (low.relabel j) (high.relabel j) extra (cap.relabel j) eq current
    have weak := rightSuccessor (suc extra) (cap.relabel j) count
    exact use β j Δ (suc extra) cert bound keep
      ⟨accepted,scan,bounded,rightSuccessor (suc extra) (suc (cap.relabel j)) weak⟩
  apply binderCases binders goal
  · let P := eqn binders z
    let G := P :: Γ
    let src := labelOutput f stored high bs es
    let dst := labelOutput f stored low bs es
    have nil : D B G (eqn binders z) := hyp
    have leftEq := nilShape binders q src nil (wk left)
    have rightEq := nilShape binders r dst nil (wk right)
    have source' : D B G (windowAt Q ctx ty src) := by
      unfold windowAt windowTape
      exact moveGraph Q (suc z) ctx ty q src leftEq (wk endpoints.sourceWindow)
    have leastA := moveGraph L (suc a) ctx ty q src leftEq (wk endpoints.sourceLeast)
    have leastB := moveGraph L (suc b) ctx ty r dst rightEq (wk endpoints.targetLeast)
    have sourceBound' : D B G (ltF src cap) := by
      obtain ⟨e⟩ := leftEq
      obtain ⟨lt⟩ := (show D B G (ltF q cap) from wk sourceBound)
      exact ⟨orderLeft cap e lt⟩
    let w := rootWitnessTerm (α := α) lowerPayload
    have kept (g : Formula α) (hg : g ∈ Γ) : g.relabel id ∈ G := by
      simpa only [renameIdentity] using (List.mem_cons_of_mem P hg)
    have chosen := budget.lower α id G w kept
      (by simpa only [Term.relabel_id] using nilWitness binders w nil)
    have wBound : D B G (ltF w (suc W)) := by simpa only [Term.relabel_id] using chosen
    apply exact_OpenActualStatBoundedLowerCountdown S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers mark lower B α G ctx ty f stored low high bs es a b cap W goal wBound sourceBound'
      (wk parsed) (wk typed) (wk finite) source' (wk strict) leastA leastB
    intro β j Δ extra cert bound keep eq acc scan less
    exact finish β j Δ extra cert bound (fun g hg => keep g (List.mem_cons_of_mem P hg)) eq acc scan less
  · intro β j Δ d tail keep cell
    have parsed' := renameInto parsed j Δ keep
    have typed' := renameInto typed j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at parsed' typed'
    have listed := renameInto finite j Δ keep
    rw [membershipRename] at listed
    have original := moveEnds Q L i ctx ty q r a b j Δ keep endpoints
    have l := renameInto left j Δ keep
    have r' := renameInto right j Δ keep
    simp only [statLambdaWrapRename,labelOutput,rawConsRename,packedBodyRename,numeralRename,
      List.map_cons,List.map_nil] at l r'
    have source := renameInto sourceBound j Δ keep
    have decrease := renameInto strict j Δ keep
    rw [orderRename] at source decrease
    let limits := moveBudget binders cap W j Δ keep budget
    apply exact_OpenActualStatWrappedBoundedLowerCountdown S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers mark lower B β Δ (binders.relabel j) d tail (ctx.relabel j) (ty.relabel j)
      (f.relabel j) (stored.relabel j) (low.relabel j) (high.relabel j) (bs.relabel j) (es.relabel j)
      (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) (cap.relabel j) (W.relabel j) (goal.relabel j)
      limits.lower source parsed' typed' listed cell l r' original.sourceWindow decrease original.sourceLeast original.targetLeast
    intro γ k Ω extra cert bound stay eq acc scan less
    let ren := k ∘ j
    have got := finish γ ren Ω extra cert bound (keepTwo keep stay)
      (by simpa only [ren,Term.relabel_relabel] using eq)
      (by simpa only [ren,Term.relabel_relabel] using acc)
      (by simpa only [Hbound,hopRename,ren,Term.relabel_relabel] using scan) less
    simpa only [ren,formulaRelabelComposition] using got

#print axioms exact_OpenActualStatBoundedTerminalLower

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalLowerProofV1
