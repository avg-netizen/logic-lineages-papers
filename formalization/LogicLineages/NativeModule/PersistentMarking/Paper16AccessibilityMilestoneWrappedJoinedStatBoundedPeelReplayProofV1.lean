module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPeelReplayTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalLowerProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalMarkProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownSyntaxProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target 4e08f0ce. The two original physical terminal atom
reports determine the original bounded path under their common prefix. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPeelReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadProofV1 (exact_OpenStatTerminalAtoms)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPeelReplayTargetsV3
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalLowerProofV1 (exact_OpenActualStatBoundedTerminalLower)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalMarkProofV1 (exact_OpenActualStatBoundedTerminalMark)
open Paper16AccessibilityMilestoneWrappedJoinedStatBoundedTerminalSupportProofV1
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapProofV1 (statLambdaWrapRename)

attribute [local irreducible] programGraph

set_option maxHeartbeats 1300000 in
theorem exact_OpenActualStatBoundedPeelReplay : OpenActualStatBoundedPeelReplay := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i
    Qc leaf old middle path decl headers mark lower B α Γ binders ctx ty q r leafA leafB a b cap W goal Hbound
    budget sourceBound targetBound parsed typed finite endpoints left right terminal use
  apply exact_OpenStatTerminalAtoms Decl B α Γ leafA leafB goal terminal
  · intro β j Δ f stored stamp bs keep eqA eqB declaration
    have scopes := moveBudget binders cap W j Δ keep budget
    have qBound := renameInto sourceBound j Δ keep
    have rBound := renameInto targetBound j Δ keep
    rw [orderRename] at qBound rBound
    have c := renameInto parsed j Δ keep
    have t := renameInto typed j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at c t
    have listed := renameInto finite j Δ keep
    rw [membershipRename] at listed
    have observed := moveEnds Q L i ctx ty q r a b j Δ keep endpoints
    have lx := renameInto left j Δ keep
    have rx := renameInto right j Δ keep
    rw [statLambdaWrapRename] at lx rx
    apply exact_OpenActualStatBoundedTerminalMark S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers mark lower B β Δ (binders.relabel j) (ctx.relabel j) (ty.relabel j) f stored stamp bs
      (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) (cap.relabel j) (W.relabel j) (goal.relabel j)
      scopes qBound rBound c t listed observed (wrapLeaf _ _ _ _ eqA lx) (wrapLeaf _ _ _ _ eqB rx) declaration
    intro γ k Ω count cert bound stay data
    let ren := k ∘ j
    have result := use γ ren Ω count cert bound (keepTwo keep stay)
      (by simpa only [Hbound,hopRename,ren,Term.relabel_relabel] using data)
    simpa only [ren,formulaRelabelComposition] using result
  · intro β j Δ f stored low high bs es keep eqA eqB decrease
    have scopes := moveBudget binders cap W j Δ keep budget
    have qBound := renameInto sourceBound j Δ keep
    have rBound := renameInto targetBound j Δ keep
    rw [orderRename] at qBound rBound
    have c := renameInto parsed j Δ keep
    have t := renameInto typed j Δ keep
    simp only [unaryRename,sucRelabel,zRelabel] at c t
    have listed := renameInto finite j Δ keep
    rw [membershipRename] at listed
    have observed := moveEnds Q L i ctx ty q r a b j Δ keep endpoints
    have lx := renameInto left j Δ keep
    have rx := renameInto right j Δ keep
    rw [statLambdaWrapRename] at lx rx
    apply exact_OpenActualStatBoundedTerminalLower S K F Decl DA R TV HV fallback origin leaves Hraw
      decl headers mark lower B β Δ (binders.relabel j) (ctx.relabel j) (ty.relabel j) f stored low high bs es
      (q.relabel j) (r.relabel j) (a.relabel j) (b.relabel j) (cap.relabel j) (W.relabel j) (goal.relabel j)
      scopes qBound rBound c t listed observed (wrapLeaf _ _ _ _ eqA lx) (wrapLeaf _ _ _ _ eqB rx) decrease
    intro γ k Ω count cert bound stay data
    let ren := k ∘ j
    have result := use γ ren Ω count cert bound (keepTwo keep stay)
      (by simpa only [Hbound,hopRename,ren,Term.relabel_relabel] using data)
    simpa only [ren,formulaRelabelComposition] using result

#print axioms exact_OpenActualStatBoundedPeelReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedPeelReplayProofV1
