module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatParentMatrixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatParentMatrixProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc sucRelabel)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
  (exact_MatrixProjectedOrdinary exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1 (exact_OpenFAbsRelativeQueries)
open Paper16AccessibilityMilestoneSharedExchangeStatParentMatrixTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageColumnTape)

attribute [local irreducible] programGraph singletonMatrixValue

private theorem statNumberedRename {α β : Type} (f stored label bs es : OTerm α) (j : α → β) :
    (labelOutput f stored label bs es).relabel j =
      labelOutput (f.relabel j) (stored.relabel j) (label.relabel j) (bs.relabel j) (es.relabel j) :=
  numberedRename f stored label bs es j

private theorem statOrdinaryRename {α β : Type} (f bs : OTerm α) (j : α → β) :
    (markInput f bs).relabel j = markInput (f.relabel j) (bs.relabel j) :=
  ordinaryRename f bs j

theorem exact_OpenStatParentMatrixImages : OpenStatParentMatrixImages := by
  intro M B α Γ arg depth q r left right f stored stamp base extras g args goal src dst leftCol rightCol use
  let raw : Fin 3 → OTerm α := ![base,extras,args]
  let tapes (n : Fin 3) : Fin 3 → OTerm α := ![arg,depth,raw n]
  refine exact_OpenFAbsRelativeQueries 3 3 (fun _ => matrixArgumentValue M) B α Γ tapes goal ?_
  intro β j Δ mapped keep out
  let a := arg.relabel j
  let d := depth.relabel j
  let b := base.relabel j
  let e := extras.relabel j
  let x := args.relabel j
  let h := f.relabel j
  let t := stored.relabel j
  let k := stamp.relabel j
  let l := left.relabel j
  let rr := right.relabel j
  let f' := g.relabel j
  let p := labelOutput h t (suc k) b e
  let target := markInput f' x
  let l' := labelOutput h t (suc k) (mapped 0) (mapped 1)
  let r' := markInput f' (mapped 2)
  have report (n : Fin 3) : D B Δ (matrixColumnReport false M a d ((raw n).relabel j) (mapped n)) := by
    simpa only [matrixColumnReport,Bool.false_eq_true,if_false,tapes,tripleInputsRename,a,d] using out n
  have bs : D B Δ (matrixColumnReport false M a d b (mapped 0)) := report 0
  have es : D B Δ (matrixColumnReport false M a d e (mapped 1)) := report 1
  have rs : D B Δ (matrixColumnReport false M a d x (mapped 2)) := report 2
  have srcEq : D B Δ (eqn (q.relabel j) p) := by
    simpa only [eqnRelabel,statNumberedRename,sucRelabel,p,h,t,k,b,e] using renameInto src j Δ keep
  have dstEq : D B Δ (eqn (r.relabel j) target) := by
    simpa only [eqnRelabel,statOrdinaryRename,target,f',x] using renameInto dst j Δ keep
  have origL : D B Δ (matrixColumnReport true M a d (q.relabel j) l) := by
    simpa only [matrixColumnReportRename,a,d,l] using renameInto leftCol j Δ keep
  have origR : D B Δ (matrixColumnReport true M a d (r.relabel j) rr) := by
    simpa only [matrixColumnReportRename,a,d,rr] using renameInto rightCol j Δ keep
  have atL := exchangeImageColumnTape true M a d (q.relabel j) p l srcEq origL
  have atR := exchangeImageColumnTape true M a d (r.relabel j) target rr dstEq origR
  have shapedL : D B Δ (matrixColumnReport true M a d p l') :=
    exact_MatrixProjectedNumbered M B β Δ a d h t (suc k) b e (mapped 0) (mapped 1) bs es
  have shapedR : D B Δ (matrixColumnReport true M a d target r') :=
    exact_MatrixProjectedOrdinary M B β Δ a d f' x (mapped 2) rs
  have sameL := (valueUnique (singletonMatrixValue M) (suc l) (suc l') ![a,d,p] atL shapedL).map cancelSuc
  have sameR := (valueUnique (singletonMatrixValue M) (suc rr) (suc r') ![a,d,target] atR shapedR).map cancelSuc
  exact use β j Δ (mapped 0) (mapped 1) (mapped 2) keep bs es rs sameL sameR

#print axioms exact_OpenStatParentMatrixImages

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatParentMatrixProofV1
