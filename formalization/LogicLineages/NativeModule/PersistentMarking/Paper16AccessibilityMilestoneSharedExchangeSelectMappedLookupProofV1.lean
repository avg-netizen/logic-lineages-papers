module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMatrixImagesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchQueryCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen target SHA-256 `f10ecf5347cbcce802b5118ea6215a15bad1c4302d5e97711948d45372e471c3`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRawListRecursion (drop lookup)
open ID1Completion.InternalRawListRecursionSyntaxProof (dropGraph lookupGraph dropRename lookupRename)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchQueryCasesProof (queryCases)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename packedBodyRename)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (exact_MatrixColumnReports matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1 (exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2 (exact_MatrixScratchParser)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeSelectMatrixImagesProofV1 (exact_OpenIndexedMatrixChoice exact_OpenMatrixSelectPrefix)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedSelectPrefixTermsTargetsV1
  (rawSelectOwnerTerm rawSelectApplyTerm rawSelectPrefixTerm)

attribute [local irreducible] programGraph
variable {α β : Type}

theorem selectNumberedRename (f ann stamp bs es : OTerm α) (j : α → β) :
    (labelOutput f ann stamp bs es).relabel j =
      labelOutput (f.relabel j) (ann.relabel j) (stamp.relabel j) (bs.relabel j) (es.relabel j) := by
  simp only [labelOutput,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]

private theorem selectApplyRename (dom cod : Ty) (f a : OTerm α) (j : α → β) :
    (rawSelectApplyTerm dom cod f a).relabel j =
      rawSelectApplyTerm dom cod (f.relabel j) (a.relabel j) := by
  simp only [rawSelectApplyTerm,rawConsRename,numeralRename,packedBodyRename,List.map_cons,List.map_nil]

theorem selectPrefixRename (domains : List Ty) (τ : Ty) (f label bs es picked : OTerm α) (j : α → β) :
    (rawSelectPrefixTerm f label bs es τ picked domains).relabel j =
      rawSelectPrefixTerm (f.relabel j) (label.relabel j) (bs.relabel j) (es.relabel j) τ (picked.relabel j) domains := by
  induction domains generalizing picked with
  | nil => rfl
  | cons dom tail ih =>
    simp only [rawSelectPrefixTerm,ih,selectApplyRename,rawSelectOwnerTerm,selectNumberedRename,numeralRename]

theorem exact_OpenSelectMappedLookup : OpenSelectMappedLookup := by
  intro M B α Γ arg depth index picked source mapped code tail goal matrix parsed dropped chosen member use
  let P := scratchMap (matrixScratchEntry M)
  apply programCases P ![code,arg,depth] goal
  intro β j Δ decoded keep mappedScratch
  simp only [tripleInputsRename] at mappedScratch
  have originalParse := renameInto parsed j Δ keep
  rw [parserRename,sucRelabel] at originalParse
  have computed := renameInto matrix j Δ keep
  rw [matrixColumnReportRename] at computed
  have mappedParse := (exact_MatrixScratchParser M B β Δ (source.relabel j) (arg.relabel j) (depth.relabel j)
    (code.relabel j) (mapped.relabel j) decoded (andI originalParse computed)).mp mappedScratch
  let i := index.relabel j
  apply queryCases (![drop,lookup] : Fin 2 → Program 2) ![i,decoded] (goal.relabel j)
  intro γ k outputs Θ stay report
  let j' := k ∘ j
  have all (φ : Formula α) (h : φ ∈ Γ) : φ.relabel j' ∈ Θ := by
    simpa only [j',formulaRelabelComposition] using stay _ (keep φ h)
  let decoded' := decoded.relabel k
  let suffix := outputs 0
  let image := outputs 1
  have view : (Fin.cons (index.relabel j') (Fin.cons decoded' (fun k => Fin.elim0 k)) :
      Fin 2 → OTerm γ) = ![index.relabel j',decoded'] := by
    funext n
    exact Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k)) n
  have atDrop : D B Θ (dropGraph suffix (index.relabel j') decoded') := by
    have moved := report 0
    change D B Θ (programGraph drop suffix (fun n => ((![i,decoded] : Fin 2 → OTerm β) n).relabel k)) at moved
    simp only [binaryInputsRename] at moved
    unfold dropGraph
    rw [view]
    simpa only [j',Term.relabel_relabel,i,decoded'] using moved
  have atLookup : D B Θ (lookupGraph image (index.relabel j') decoded') := by
    have moved := report 1
    change D B Θ (programGraph lookup image (fun n => ((![i,decoded] : Fin 2 → OTerm β) n).relabel k)) at moved
    simp only [binaryInputsRename] at moved
    unfold lookupGraph
    rw [view]
    simpa only [j',Term.relabel_relabel,i,decoded'] using moved
  have sourceParse := renameInto parsed j' Θ all
  simp only [parserRename,sucRelabel] at sourceParse
  have newParse : D B Θ (parserGraph (suc decoded') (mapped.relabel j')) := by
    simpa only [parserRename,sucRelabel,j',Term.relabel_relabel] using renameInto mappedParse k Θ stay
  have actualMatrix := renameInto matrix j' Θ all
  rw [matrixColumnReportRename] at actualMatrix
  have sourceDrop := renameInto dropped j' Θ all
  simp only [dropRename,sucRelabel] at sourceDrop
  have sourceLookup := renameInto chosen j' Θ all
  rw [lookupRename] at sourceLookup
  have sourceMember := renameInto member j' Θ all
  rw [graphRename] at sourceMember
  have paid := exact_OpenIndexedMatrixChoice M B γ Θ (arg.relabel j') (depth.relabel j') (index.relabel j')
    (source.relabel j') (mapped.relabel j') (code.relabel j') decoded' (tail.relabel j') suffix (picked.relabel j') image
    actualMatrix sourceParse newParse sourceDrop atDrop sourceLookup atLookup sourceMember
  have exactChoice : SelectIndexedImage M B Θ (arg.relabel j') (depth.relabel j') (index.relabel j')
      (mapped.relabel j') (picked.relabel j') decoded' suffix image :=
    ⟨newParse,atDrop,andL (andR paid),atLookup,andR (andR paid),andL paid⟩
  simpa only [j',formulaRelabelComposition] using use γ j' Θ decoded' suffix image all exactChoice

theorem exact_OpenPreparedSelectMatrixReplay : OpenPreparedSelectMatrixReplay := by
  intro M domains τ B α Γ arg depth index picked f ann label bs es code tail left right extra goal
    leftMatrix rightMatrix parser dropAt lookupAt inList use
  apply exact_MatrixColumnReports false M B α Γ arg depth bs goal
  intro β j Δ b keep mapBase
  apply exact_MatrixColumnReports false M B β Δ (arg.relabel j) (depth.relabel j) (es.relabel j) (goal.relabel j)
  intro γ k Θ e stay mapExtras
  let j' := k ∘ j
  have all (φ : Formula α) (h : φ ∈ Γ) : φ.relabel j' ∈ Θ := by
    simpa only [j',formulaRelabelComposition] using stay _ (keep φ h)
  let a := arg.relabel j'
  let d := depth.relabel j'
  let i := index.relabel j'
  let base := bs.relabel j'
  let extras := es.relabel j'
  let baseImage := b.relabel k
  let chosen := picked.relabel j'
  let f' := f.relabel j'
  let ann' := ann.relabel j'
  let lb := label.relabel j'
  have bm : D B Θ (matrixColumnReport false M a d base baseImage) := by
    simpa only [matrixColumnReportRename,a,d,base,baseImage,j',Term.relabel_relabel] using renameInto mapBase k Θ stay
  have em : D B Θ (matrixColumnReport false M a d extras e) := by
    simpa only [a,d,extras,j',Term.relabel_relabel] using mapExtras
  have rawChosen : D B Θ (matrixColumnReport false M a d (if extra then extras else base) (if extra then e else baseImage)) := by
    cases extra <;> assumption
  let raw : OTerm α := if extra then es else bs
  have parsed : D B Θ (parserGraph (suc (code.relabel j')) (if extra then extras else base)) := by
    have prior := renameInto parser j' Θ all
    simp only [parserRename,sucRelabel] at prior
    cases extra <;> exact prior
  have dropSource := renameInto dropAt j' Θ all
  simp only [dropRename,sucRelabel] at dropSource
  have lookupSource := renameInto lookupAt j' Θ all
  rw [lookupRename] at lookupSource
  have memberSource := renameInto inList j' Θ all
  rw [graphRename] at memberSource
  rw [formulaRelabelComposition]
  apply exact_OpenSelectMappedLookup M B γ Θ a d i chosen (if extra then extras else base)
    (if extra then e else baseImage) (code.relabel j') (tail.relabel j') (goal.relabel j')
    rawChosen parsed dropSource lookupSource memberSource
  intro δ m Ξ decoded suffix image preserve selected
  let ren := m ∘ j'
  have transfer (φ : Formula α) (h : φ ∈ Γ) : φ.relabel ren ∈ Ξ := by
    simpa only [ren,formulaRelabelComposition] using preserve _ (all φ h)
  let bm' := renameInto bm m Ξ preserve
  let em' := renameInto em m Ξ preserve
  have mappedBase : D B Ξ (matrixColumnReport false M (arg.relabel ren) (depth.relabel ren)
      (bs.relabel ren) (baseImage.relabel m)) := by
    simpa only [matrixColumnReportRename,a,d,base,ren,Term.relabel_relabel] using bm'
  have mappedExtras : D B Ξ (matrixColumnReport false M (arg.relabel ren) (depth.relabel ren)
      (es.relabel ren) (e.relabel m)) := by
    simpa only [matrixColumnReportRename,a,d,extras,ren,Term.relabel_relabel] using em'
  have pickedImage : D B Ξ (matrixColumnReport true M (arg.relabel ren) (depth.relabel ren) (picked.relabel ren) image) := by
    simpa only [a,d,chosen,ren,Term.relabel_relabel] using selected.matrix
  let q' := labelOutput (f.relabel ren) (ann.relabel ren) (suc (label.relabel ren))
    (bs.relabel ren) (es.relabel ren)
  let r' := rawSelectPrefixTerm (f.relabel ren) (label.relabel ren) (bs.relabel ren) (es.relabel ren) τ (picked.relabel ren) domains
  let qImage := labelOutput (f.relabel ren) (ann.relabel ren) (suc (label.relabel ren))
    (baseImage.relabel m) (e.relabel m)
  let rImage := rawSelectPrefixTerm (f.relabel ren) (label.relabel ren) (baseImage.relabel m) (e.relabel m) τ image domains
  have src : D B Ξ (matrixColumnReport true M (arg.relabel ren) (depth.relabel ren) q' (left.relabel ren)) := by
    simpa only [matrixColumnReportRename,selectNumberedRename,sucRelabel,q'] using renameInto leftMatrix ren Ξ transfer
  have dst : D B Ξ (matrixColumnReport true M (arg.relabel ren) (depth.relabel ren) r' (right.relabel ren)) := by
    simpa only [matrixColumnReportRename,selectPrefixRename,r'] using renameInto rightMatrix ren Ξ transfer
  have src' : D B Ξ (matrixColumnReport true M (arg.relabel ren) (depth.relabel ren) q' qImage) :=
    exact_MatrixProjectedNumbered M B δ Ξ (arg.relabel ren) (depth.relabel ren) (f.relabel ren)
      (ann.relabel ren) (suc (label.relabel ren)) (bs.relabel ren) (es.relabel ren)
      (baseImage.relabel m) (e.relabel m) mappedBase mappedExtras
  have dst' : D B Ξ (matrixColumnReport true M (arg.relabel ren) (depth.relabel ren) r' rImage) :=
    exact_OpenMatrixSelectPrefix M domains τ B δ Ξ (arg.relabel ren) (depth.relabel ren) (f.relabel ren)
      (label.relabel ren) (bs.relabel ren) (es.relabel ren) (baseImage.relabel m) (e.relabel m)
      (picked.relabel ren) image mappedBase mappedExtras pickedImage
  have eqLeft := (valueUnique (singletonMatrixValue M) (suc (left.relabel ren)) (suc qImage)
    ![arg.relabel ren,depth.relabel ren,q'] src src').map cancelSuc
  have eqRight := (valueUnique (singletonMatrixValue M) (suc (right.relabel ren)) (suc rImage)
    ![arg.relabel ren,depth.relabel ren,r'] dst dst').map cancelSuc
  have chosen' : SelectIndexedImage M B Ξ (arg.relabel ren) (depth.relabel ren) (index.relabel ren)
      (if extra then e.relabel m else baseImage.relabel m) (picked.relabel ren) decoded suffix image := by
    cases extra <;> simpa only [ren,a,d,i,chosen,Term.relabel_relabel,Bool.false_eq_true,if_false,if_true]
      using selected
  simpa only [ren,formulaRelabelComposition] using use δ ren Ξ (baseImage.relabel m) (e.relabel m)
    decoded suffix image transfer eqLeft eqRight chosen'

#print axioms selectNumberedRename
#print axioms selectPrefixRename
#print axioms exact_OpenSelectMappedLookup
#print axioms exact_OpenPreparedSelectMatrixReplay

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeSelectMappedLookupProofV1
