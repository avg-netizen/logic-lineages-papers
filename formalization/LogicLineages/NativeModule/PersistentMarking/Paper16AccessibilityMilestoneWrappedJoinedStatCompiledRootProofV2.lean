module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRootTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCanonicalPhysicalGateProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStreamsEarlierProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaPrefixScopeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnCoverageProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLeastOnFixedPointProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalStrictAuxWindowTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Frozen 71261bf1. Exact source readouts feed the actual selected least
on both old typed endpoints before the original compiled Stat gate. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCompiledRootProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow exact_OpenJoinedAuxiliaryWindow)
open NumberedWindowInternalLiteralLambdaPrefixScopeProof (fiveInputsRename)
open NumberedWindowInternalLiteralLeastOnCoverageProof (exact_OpenLeastOnFromCoverage)
open NumberedWindowInternalLiteralLeastOnFixedPointProof (casesLeastOn)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSealedWindowProof (exact_OpenSealedWindow)
open NumberedWindowInternalStrictAuxWindowTargets (strictAuxWindow)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open NumberedWindowInternalLiteralTypedMemoLeastLawsProof (memoFilteredLeast MemoSelectedReports)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1 (compiledStat)
open Paper16AccessibilityMilestoneStructuralStackExchangeJoinedLeastProofV1 (exact_JoinedStructuralLeastLaws)
open Paper16AccessibilityMilestoneWrappedJoinedStatCanonicalPhysicalGateProofV1 (exact_OpenStatCanonicalPhysicalGate)
open Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceProofV1 (exact_OpenStatPhysicalSource moveStatShape)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open Paper16AccessibilityMilestoneWrappedJoinedStatFrontTargetsV1 (statFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRankTargetsV1 (statRankFrontLeaf)
open Paper16AccessibilityMilestoneWrappedJoinedStatRootTargetsV2
open Paper16AccessibilityMilestoneWrappedJoinedStatStreamsEarlierProofV1 (moveBagReads moveBags keepReports)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem withSelectedLeast (s : Settings) (base : Program 2) (T V TV M : Program 1) (Base : Program 4)
    (ctx ty raw : OTerm α) (goal : Formula α)
    (selected : MemoSelectedReports (measuredStrictCover V TV M) s Base)
    (held : D B Γ (windowAt (joinedAuxiliaryWindow s base T V TV M) ctx ty raw))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (k : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (programGraph (memoFilteredLeast (measuredStrictCover V TV M) Base s) (suc k)
        ![ctx.relabel j,ty.relabel j,raw.relabel j]) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let C := measuredStrictCover V TV M
  let E := recursiveTypedMemo Base
  have strict := ((exact_OpenJoinedAuxiliaryWindow s base T V TV M ctx ty raw).mp held).1
  have covered := ((exact_OpenSealedWindow C s (strictAuxWindow base T) ctx ty raw).1 strict).2
  apply casesLeastOn C E s ctx ty raw goal (exact_OpenLeastOnFromCoverage C E s ctx ty raw covered)
  intro β j Δ k keep active
  exact use β j Δ k keep (selected B β Δ (ctx.relabel j) (ty.relabel j) (raw.relabel j) k active)

set_option maxHeartbeats 1150000 in
theorem exact_OpenStatCompiledRoot : OpenStatCompiledRoot := by
  intro S K F Decl DA R TV HV fallback origin leaves Hraw s Pl Tg base V Va H Pex X baseM C Q Base L U cv i Qc
    leaf old middle path decl headers tvOK ranks mark lower installed B α Γ ctx ty q w r payload guard held source target context
  let test := compiledStat S K C i Q L path permutation Qc
  let goal := programGraph test (suc z) ![ctx,ty,q,w,r]
  obtain ⟨_,_,_,seen⟩ := exact_JoinedStructuralLeastLaws s Pex base Tg V TV fallback
  let ranked := statRankFrontLeaf S K (statMarkFrontLeaf Decl (statFrontLeaf origin))
  apply exact_OpenStatPhysicalSource S K Decl origin (leafAtAuxiliary ranked) rfl B α Γ q payload r
    goal guard (installed B α Γ q payload r held)
  intro β j Δ f ann label bs es g ts part kept removed added src dst ks rs ads left right keep shape reads bags scan rank
  have qQ := renameInto source j Δ keep
  rw [windowRename] at qQ
  apply withSelectedLeast s base Tg V TV baseM Base (ctx.relabel j) (ty.relabel j) (q.relabel j)
    (goal.relabel j) seen qQ
  intro γ k Ω a stay la
  let jk := k ∘ j
  have dstWin := renameInto target jk Ω (keepReports keep stay)
  rw [windowRename] at dstWin
  apply withSelectedLeast s base Tg V TV baseM Base (ctx.relabel jk) (ty.relabel jk) (r.relabel jk)
    ((goal.relabel j).relabel k) seen dstWin
  intro δ m Ξ b carry lb
  let onwards := m ∘ k
  let ren := onwards ∘ j
  let retained := keepReports stay carry
  let all := keepReports keep retained
  let c := ctx.relabel ren
  let t := ty.relabel ren
  let q' := q.relabel ren
  let r' := r.relabel ren
  let w' := w.relabel ren
  let payload' := payload.relabel ren
  let a' := a.relabel m
  let bs' := bs.relabel onwards
  let ts' := ts.relabel onwards
  let kept' := kept.relabel onwards
  let removed' := removed.relabel onwards
  let added' := added.relabel onwards
  let src' := src.relabel onwards
  let dst' := dst.relabel onwards
  let ks' := ks.relabel onwards
  let rs' := rs.relabel onwards
  let ads' := ads.relabel onwards
  let left' := left.relabel onwards
  let right' := right.relabel onwards
  have sourceL' := renameInto la m Ξ carry
  simp only [programRename,tripleInputsRename,sucRelabel] at sourceL'
  have sourceL : D B Ξ (programGraph L (suc a') ![c,t,q']) := by
    simpa only [a',c,t,q',ren,onwards,Term.relabel_relabel,Function.comp_assoc] using sourceL'
  have targetL : D B Ξ (programGraph L (suc b) ![c,t,r']) := by
    simpa only [c,t,r',ren,onwards,jk,Term.relabel_relabel,Function.comp_assoc] using lb
  have winQ := renameInto source ren Ξ all
  have winR := renameInto target ren Ξ all
  rw [windowRename] at winQ winR
  have physical := moveStatShape _ _ _ _ _ _ _ _ _ _ _ _ _ _ onwards retained shape
  have parsed := renameInto context ren Ξ all
  simp only [unaryRename,sucRelabel,zRelabel] at parsed
  have markScan := renameInto scan onwards Ξ retained
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at markScan
  have rankCheck := renameInto rank onwards Ξ retained
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at rankCheck
  have done := exact_OpenStatCanonicalPhysicalGate S K F Decl DA R TV HV fallback origin leaves Hraw
    decl headers tvOK ranks mark lower B δ Ξ c t q' w' r' payload' a' b (f.relabel onwards) (ann.relabel onwards)
    (label.relabel onwards) bs' (es.relabel onwards) (g.relabel onwards) ts' (part.relabel onwards)
    kept' removed' added' src' dst' ks' rs' ads' left' right'
    (by simpa only [q',r',payload',ren,Term.relabel_relabel] using physical)
    (moveBagReads _ _ _ _ _ _ _ _ _ _ _ _ onwards retained reads) (moveBags _ _ _ _ _ onwards retained bags)
    markScan (by simpa only [q',r',payload',ren,Term.relabel_relabel] using rankCheck)
    winQ winR sourceL targetL parsed
  simpa only [goal,test,programRename,fiveInputsRename,sucRelabel,zRelabel,c,t,q',r',w',ren,onwards,
    Term.relabel_relabel,formulaRelabelComposition,Function.comp_assoc] using done

#print axioms exact_OpenStatCompiledRoot

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCompiledRootProofV2
