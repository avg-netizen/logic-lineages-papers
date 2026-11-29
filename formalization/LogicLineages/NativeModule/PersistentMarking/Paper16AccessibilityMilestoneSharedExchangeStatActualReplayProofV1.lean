module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatActualReplayTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImageSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatReplayFromImagesProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen target SHA-256 78f4ad8adce359bd02505bd311bc08ff91dc23eef0a0814fd79b8b185bc41fb3. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatActualReplayProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1 (rootMatrixTapeRename)
open Paper16AccessibilityMilestoneSharedExchangeStatActualReplayTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeStatImageSourceProofV1 (exact_OpenActualStatImageSource)
open Paper16AccessibilityMilestoneSharedExchangeStatReplayFromImagesProofV1 (exact_OpenStatReplayFromImages)
open Paper16AccessibilityMilestoneSharedExchangeTransparentStatTargetsV2 (transparentStatLeaf)

attribute [local irreducible] programGraph typedStrictDualRaw constructorExt

set_option Elab.async false in
set_option maxHeartbeats 650000 in
theorem exact_OpenActualStatMatrixReplay : OpenActualStatMatrixReplay := by
  intro S K A F Decl DA R TV HV fallback origin leaves s P Tg base V Va Ann H M Pex X baseM C Q Base L U
    cv i Qc ranked leaf old headers same read rawEq reattach
    fuel α Γ arg depth srcCtx dstCtx ty q w r left right payload goal B tape guardOK leafOK use
  let leafOrigin := transparentStatLeaf S K Va Decl origin
  apply exact_OpenActualStatImageSource S K A F Decl DA R TV HV fallback leafOrigin leaves
    headers read rawEq fuel α Γ arg depth srcCtx dstCtx ty q w r left right payload goal tape guardOK leafOK
  intro β j Δ f ann stamp bs es g ts part kept removed added src dst ks rs ads leftAppend rightAppend
    imageBase imageExtras imageArgs baseTypes argTypes image keep shape rank scan
    leftEq rightEq baseTyped argsTyped parseBase parseArgs maps perms positive
  let a := arg.relabel j
  let d := depth.relabel j
  let c := dstCtx.relabel j
  let t := ty.relabel j
  let x := left.relabel j
  let y := right.relabel j
  have atTarget := rootMatrixTapeRename Va Q M A.raw arg depth srcCtx dstCtx ty q w r left right
    j Δ keep tape
  apply exact_OpenStatReplayFromImages S K F Decl DA R TV HV fallback origin leaves A.raw headers same
    M B (reattach fuel) β Δ a d c t (q.relabel j) (payload.relabel j) (r.relabel j) x y
    f ann stamp bs es g ts imageBase imageExtras imageArgs rs ads image (goal.relabel j)
    shape.numbered shape.ordinary rank leftEq rightEq atTarget.leftWindow atTarget.rightWindow
    parseBase parseArgs scan (maps 3) (maps 4) perms positive
  intro γ k Ω newPayload stay accepted
  let ren := k ∘ j
  have carry (h : Formula α) (mem : h ∈ Γ) : h.relabel ren ∈ Ω := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep h mem)
  have done := use γ ren Ω newPayload carry
    (by simpa only [c,t,x,y,ren,Term.relabel_relabel] using accepted)
  simpa only [ren,formulaRelabelComposition] using done

#print axioms exact_OpenActualStatMatrixReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatActualReplayProofV1
