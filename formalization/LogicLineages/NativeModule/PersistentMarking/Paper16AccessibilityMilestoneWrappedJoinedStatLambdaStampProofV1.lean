module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaStampTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleNumberedStampProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLambdaParallelWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWindowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Frozen target SHA-256 711469dfe205b3a4a361ce03d2c452bc8f28af352799838a5fdd9a420383015d. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaStampProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleNumberedStampProofV1 (exact_OpenNumberedStampWindow)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeLambdaParallelWindowProofV1 (exact_OpenLexicalLambdaParentWindow)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWindowsProofV1 (exact_OpenStatLambdaBodyWindows)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaStampTargetsV1

attribute [local irreducible] programGraph

private theorem labelRename {α β : Type} (h t k bs es : OTerm α) (j : α → β) :
    (labelOutput h t k bs es).relabel j =
      labelOutput (h.relabel j) (t.relabel j) (k.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [labelOutput,rawConsRename,packedBodyRename,numeralRename,List.map_cons,List.map_nil]

private theorem retape {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)} (Q : Program 3)
    (c t u raw : OTerm α) (same : D B Γ (eqn t u)) (h : D B Γ (windowAt Q c t raw)) :
    D B Γ (windowAt Q c u raw) :=
  inputsTransport Q (suc z) ![c,t,raw] ![c,u,raw]
    (fun i => Fin.cases ⟨refl c⟩ (Fin.cases same (Fin.cases ⟨refl raw⟩ (fun k => Fin.elim0 k))) i) h

set_option maxHeartbeats 770000 in
theorem exact_OpenStatSingleLambdaStampWindow : OpenStatSingleLambdaStampWindow := by
  intro S K F Decl DA R TV HV fallback s Pl V Q decl headers B α Γ ctx ty binder head stored high stamp bs es ctxOK known
  let src := labelOutput head stored high bs es
  let dst := labelOutput head stored stamp bs es
  let goal := windowAt Q ctx ty (lambdaTerm binder dst)
  apply exact_OpenStatLambdaBodyWindows S K F Decl DA R TV HV fallback decl headers
    B α Γ ctx ty binder src src goal ctxOK known known
  intro β j Δ cod keep typeEq _ body _
  let c := ctx.relabel j
  let t := ty.relabel j
  let d := binder.relabel j
  let oldBody := labelOutput (head.relabel j) (stored.relabel j) (high.relabel j) (bs.relabel j) (es.relabel j)
  let newBody := labelOutput (head.relabel j) (stored.relabel j) (stamp.relabel j) (bs.relabel j) (es.relabel j)
  have rewritten : D B Δ (windowAt Q (rawCons d c) cod oldBody) := by
    simpa only [src,oldBody,d,c,labelRename] using body
  have child := exact_OpenNumberedStampWindow S K F Decl DA R TV HV fallback decl headers B β Δ
    (rawCons d c) cod (head.relabel j) (stored.relabel j) (high.relabel j) (stamp.relabel j)
    (bs.relabel j) (es.relabel j) rewritten
  have sample : D B Δ (windowAt Q c t (lambdaTerm d oldBody)) := by
    simpa only [src,windowRename,lambdaRename,labelRename,d,c,t,oldBody]
      using renameInto (show D B Γ (windowAt Q ctx ty (lambdaTerm binder src)) from known) j Δ keep
  have built := exact_OpenLexicalLambdaParentWindow S K F Decl DA R TV HV fallback decl headers
    B β Δ c d cod oldBody newBody (retape Q c t (rawCons d cod) (lambdaTerm d oldBody) typeEq sample) child
  have result := retape Q c (rawCons d cod) t (lambdaTerm d newBody) (typeEq.map symm) built
  simpa only [goal,dst,windowRename,lambdaRename,labelRename,d,c,t,newBody] using result

#print axioms exact_OpenStatSingleLambdaStampWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaStampProofV1
