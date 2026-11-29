module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankImagePartitionTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatImagePartitionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankImagePartitionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawDispatchProofV1 (exact_OpenTypedStrictDualRawReports)
open Paper16AccessibilityMilestoneConstructorStepExtProofV1 (exact_ExtErase)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchScopeProofV1 (rootMatrixTapeRename)
open Paper16AccessibilityMilestoneSharedExchangeRootMatrixDispatchTargetsV1 (RootMatrixTape)
open Paper16AccessibilityMilestoneSharedExchangeStatImagePartitionProofV1 (exact_OpenStatImageTypedPartition)
open Paper16AccessibilityMilestoneSharedExchangeStatRankImagePartitionTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeStatRankLeafReadProofV1 (exact_OpenStatRankLeafThroughHead)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceProofV1 (exact_OpenStatPhysicalSource moveStatShape)

attribute [local irreducible] programGraph typedStrictDualRaw constructorExt

set_option Elab.async false in
set_option maxHeartbeats 650000 in
theorem exact_OpenActualStatRankImagePartition : OpenActualStatRankImagePartition := by
  intro S K A F Decl DA R TV HV fallback originLeaf s P Tg base V Va Ann H M Pex X baseM C Q Base L U
    cv i Qc copyOrigin copyBase replayBase replayLeaf selectOrigin leaves leaf old Pa headers rawEq
    fuel α Γ arg depth srcCtx dstCtx ty q w r left right payload goal B tape guardOK leafOK use
  let W := sourceWindow K
  have atRaw := tape.source
  rw [rawEq] at atRaw
  have original : D B Γ (programGraph old (suc z) ![srcCtx,ty,q,w,r]) :=
    exact_ExtErase S K C A.contextGuard A.typeGuard A.scalar Q A.least (chosenH A.probes W)
      Qc old B α Γ srcCtx ty q w r atRaw
  have oldWindows := exact_OpenTypedStrictDualRawReports C s leaf Ann base base Tg Va Tg B α Γ
    srcCtx ty q w r original
  have targetQ : D B Γ (windowAt Q srcCtx ty r) :=
    (exact_OpenJoinedAuxiliaryWindow s base Tg V TV baseM srcCtx ty r).mpr
      ⟨andR (andR oldWindows),andR (andR (andL oldWindows))⟩
  have innerLeaf : D B Γ (bit (leafAtAuxiliary (leafAtAuxiliary replayLeaf) 4) ![q,payload,r]) :=
    exact_OpenStatRankLeafThroughHead S K Va Ann Decl U replayBase B α Γ q payload r leafOK
  refine exact_OpenStatPhysicalSource S K Decl replayBase (leafAtAuxiliary replayLeaf)
    rfl B α Γ q payload r goal guardOK innerLeaf ?_
  intro β j Δ f stored stamp baseArgs extras g args part kept removed added src dst ks rs ads
    joinedSource joinedTarget keep shape reads bags scan rank
  let e := arg.relabel j
  let d := depth.relabel j
  let before := srcCtx.relabel j
  let after := dstCtx.relabel j
  let t := ty.relabel j
  let a := q.relabel j
  let b := r.relabel j
  let l := left.relabel j
  let rr := right.relabel j
  have windows : RootMatrixTape B Δ Va Q M A.raw e d before after t a (w.relabel j) b l rr :=
    rootMatrixTapeRename Va Q M A.raw arg depth srcCtx dstCtx ty q w r left right j Δ keep tape
  have typedTarget : D B Δ (windowAt Q before t b) := by
    simpa only [windowRename,before,t,b] using renameInto targetQ j Δ keep
  refine exact_OpenStatImageTypedPartition S K F Decl DA R TV HV fallback headers M B β Δ e d before after
    t a b l rr f stored stamp baseArgs extras g args kept removed added src dst ks rs ads joinedSource joinedTarget
    (goal.relabel j) windows.sourceWindow typedTarget windows.leftWindow windows.rightWindow
    shape.numbered shape.ordinary windows.leftColumn windows.rightColumn reads bags ?_
  intro γ k Θ mappedBase mappedExtras mappedArgs baseTypes argsTypes images stay
    leftEq rightEq leftTyped rightTyped parsedBase parsedArgs maps permutations positive
  let ren := k ∘ j
  have all (p : Formula α) (mem : p ∈ Γ) : p.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep p mem)
  have sourceShape := moveStatShape (q.relabel j) (payload.relabel j) (r.relabel j) f stored stamp baseArgs
    extras g args part kept removed added k stay shape
  have scan' := renameInto scan k Θ stay
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at scan'
  have rank' := renameInto rank k Θ stay
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel,Term.relabel_relabel] at rank'
  have result := use γ ren Θ (f.relabel k) (stored.relabel k) (stamp.relabel k) (baseArgs.relabel k)
    (extras.relabel k) (g.relabel k) (args.relabel k) (part.relabel k) (kept.relabel k)
    (removed.relabel k) (added.relabel k) (src.relabel k) (dst.relabel k) (ks.relabel k) (rs.relabel k)
    (ads.relabel k) (joinedSource.relabel k) (joinedTarget.relabel k) mappedBase mappedExtras mappedArgs
    baseTypes argsTypes images all
    (by simpa only [ren,Term.relabel_relabel] using sourceShape)
    (by simpa only [ren] using rank') scan'
    (by simpa only [l,ren,Term.relabel_relabel] using leftEq)
    (by simpa only [rr,ren,Term.relabel_relabel] using rightEq)
    (by simpa only [after,ren,Term.relabel_relabel] using leftTyped)
    (by simpa only [after,ren,Term.relabel_relabel] using rightTyped)
    parsedBase parsedArgs (by simpa only [e,d,ren,Term.relabel_relabel] using maps) permutations positive
  simpa only [ren,formulaRelabelComposition] using result

#print axioms exact_OpenActualStatRankImagePartition

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatRankImagePartitionProofV1
