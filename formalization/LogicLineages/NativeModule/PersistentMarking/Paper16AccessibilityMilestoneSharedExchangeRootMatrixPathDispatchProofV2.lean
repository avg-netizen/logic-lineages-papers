module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixPathDispatchTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixNonStatCasesProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedRootCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixPathDispatchProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralRootDispatchNumericProof (shapes)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixNonStatCasesProofV2 (exact_OpenActualRootMatrixNonStatCases)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixPathDispatchTargetsV2
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneWrappedJoinedRootCasesProofV1 (exact_OpenStrictDualRootPayloadCases)

attribute [local irreducible] programGraph typedStrictDualRaw constructorExt

set_option Elab.async false in
set_option maxHeartbeats 260000 in
theorem exact_OpenActualRootMatrixPathDispatch : OpenActualRootMatrixPathDispatch := by
  intro S K A F Decl DA R TV HV fallback copyOrigin selectOrigin s P Tg base V Va Ann H M Pex X
    baseM C Q Base L U cv i Qc leaves leaf old declaration headers tag0 tag1 tag3 tag5 tag7
    ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot
    fuel strict α Γ arg depth src dst ty q w r left right goal B mode tape isRoot useRaw useStat
  have wrapped := tape.source
  rw [rawEq] at wrapped
  have oldRun : D B Γ (programGraph old (suc z) ![src,ty,q,w,r]) :=
    exact_ExtErase S K C A.contextGuard A.typeGuard A.scalar Q A.least (chosenH A.probes (sourceWindow K))
      Qc old B α Γ src ty q w r wrapped
  let other := lambdaFallback (headOther (typedConstructorFrames Ann))
  refine exact_OpenStrictDualRootPayloadCases C s leaf other base base Tg Va Tg B α Γ
    src ty q w r goal ?_ isRoot ?_
  · simpa only [old,typedStrictDualRaw,other] using oldRun
  · intro β j Δ tag arity payload fields keep shape length witness _ payloadEq guardOK leafOK
    let x := arg.relabel j
    let d := depth.relabel j
    let source := src.relabel j
    let dest := dst.relabel j
    let t := ty.relabel j
    let a := q.relabel j
    let w' := w.relabel j
    let b := r.relabel j
    let l := left.relabel j
    let r' := right.relabel j
    have arguments : RootMatrixMode B Δ x strict := rootMatrixModeRename arg strict j Δ keep mode
    have data : RootMatrixTape B Δ Va Q M A.raw x d source dest t a w' b l r' :=
      rootMatrixTapeRename Va Q M A.raw arg depth src dst ty q w r left right j Δ keep tape
    by_cases isStat : tag = 4
    · subst tag
      have lone : arity = 1 := by simpa [shapes] using shape
      rw [lone] at length guardOK
      have one : ∃ index, fields = [index] := by
        cases fields with
        | nil => simp at length
        | cons index tail =>
          have empty : tail = [] := by simpa using length
          exact ⟨index,by rw [empty]⟩
      obtain ⟨index,rfl⟩ := one
      exact useStat β j Δ payload index keep arguments data witness payloadEq guardOK leafOK
    · have preserved : D B Δ (rootMatrixResult strict A.raw dest t l w' r') :=
        exact_OpenActualRootMatrixNonStatCases S K A F Decl DA R TV HV fallback copyOrigin selectOrigin
          declaration headers tag0 tag1 tag3 tag5 tag7 ctxEq tyEq leastEq scalarEq rawEq copyRoot selectRoot
          fuel strict β Δ x d source dest t a w' b l r' payload tag arity fields isStat shape length
          witness payloadEq leafOK arguments data
      exact useRaw β j Δ keep preserved

#print axioms exact_OpenActualRootMatrixPathDispatch

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixPathDispatchProofV2
