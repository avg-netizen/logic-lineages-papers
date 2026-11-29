module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootPathProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatActualReplayProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootReplayProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3 (lexicalFreshWindow)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (rootMatrixResult)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2 (transparentStatLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatCheckedTargetsV1 (maskedTransparentStatLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentFAbsTargetsV1 (transparentFAbsLeaf)
open Paper16AccessibilityMilestoneSharedExchangeTransparentSelectTargetsV2 (guardedTransparentSelectLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedCopyFrontTargetsV1 (copyFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedSelectFrontTargetsV1 (selectFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRootTargetsV2 (StatPhysicalLeafRead)
open Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1 (exact_OpenStatRankLeafThroughHead)
open Paper16AccessibilityMilestoneSharedExchangeStatActualReplayProofV1 (exact_OpenActualStatMatrixReplay)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatRootPathProofV1 (exact_OpenActualTransparentStatRootPathDispatch)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1 (exact_ExchangeDisjunctionRight)
open Paper16AccessibilityMilestoneCommonTupleTransparentStatRootReplayTargetsV1
attribute [local irreducible] programGraph typedStrictDualRaw constructorExt lexicalFreshWindow memoFilteredLeast
  typedTermPrograms matrixColumnReport

private theorem rawResult (strict : Bool) (raw : Program 5) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (ctx ty left cert right : OTerm α)
    (accepted : D B Γ (programGraph raw (ID1Completion.InternalTagArithmeticSyntaxProof.suc
      ID1Completion.InternalTagArithmeticSyntaxProof.z) ![ctx,ty,left,cert,right])) :
    D B Γ (rootMatrixResult strict raw ctx ty left cert right) := by
  cases strict
  · exact exact_ExchangeDisjunctionRight B α Γ _ _ accepted
  · exact accepted

set_option Elab.async false in
set_option maxHeartbeats 1200000 in
theorem exact_OpenActualTransparentStatRootReplay : OpenActualTransparentStatRootReplay := by
  intro S K A F Decl DA R TV HV fallback originLeaf s P Tg base V Va Ann H M Pex X
    baseM C Q Base L U cv i Qc copyOrigin copyBase replayBase replayLeaf selectOrigin leaves leaf old
    declaration headers ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot statRoot
    fuel strict α Γ arg depth src dst ty q w r left right goal B mode tape isRoot use
  have four : leaves 4 = maskedTransparentStatLeaf S K Va Decl replayBase 4 := by
    simp only [leaves,copyFrontLeaf,selectFrontLeaf,guardedTransparentSelectLeaf,
      if_neg (show (4 : Nat) ≠ 3 by decide),if_neg (show (4 : Nat) ≠ 2 by decide),
      selectOrigin,transparentFAbsLeaf,if_neg (show (4 : Nat) ≠ 5 by decide),
      replayLeaf,maskedTransparentStatLeaf]
  have read : StatPhysicalLeafRead leaf (maskedTransparentStatLeaf S K Va Decl replayBase) :=
    exact_OpenStatRankLeafThroughHead S K Va Ann Decl U (transparentStatLeaf S K Va Decl replayBase)
  apply exact_OpenActualTransparentStatRootPathDispatch S K A F Decl DA R TV HV fallback originLeaf
    declaration headers ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot
    fuel strict α Γ arg depth src dst ty q w r left right goal mode tape isRoot
  · intro β j Δ keep result
    exact use β j Δ (w.relabel j) keep result
  · intro β j Δ payload index keep movedMode movedTape packed shape guard seen
    apply exact_OpenActualStatMatrixReplay S K A F Decl DA R TV HV fallback replayBase leaves
      headers four read rawEq statRoot fuel β Δ (arg.relabel j) (depth.relabel j)
      (src.relabel j) (dst.relabel j) (ty.relabel j) (q.relabel j) (w.relabel j) (r.relabel j)
      (left.relabel j) (right.relabel j) payload (goal.relabel j) movedTape guard seen
    intro γ k Ω fresh stay accepted
    have retained (p : Formula α) (mem : p ∈ Γ) : p.relabel (k ∘ j) ∈ Ω := by
      simpa only [formulaRelabelComposition] using stay _ (keep p mem)
    have result := rawResult strict A.raw B γ Ω ((dst.relabel j).relabel k) ((ty.relabel j).relabel k)
      ((left.relabel j).relabel k) (rootWitnessTerm fresh) ((right.relabel j).relabel k) accepted
    have answered := use γ (k ∘ j) Ω (rootWitnessTerm fresh) retained
      (by simpa only [Term.relabel_relabel] using result)
    simpa only [formulaRelabelComposition] using answered
#print axioms exact_OpenActualTransparentStatRootReplay
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTransparentStatRootReplayProofV1
