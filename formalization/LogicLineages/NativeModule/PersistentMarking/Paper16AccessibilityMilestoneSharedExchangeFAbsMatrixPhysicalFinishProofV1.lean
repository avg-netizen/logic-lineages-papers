module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalFinishProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyTargetsV1
  (lexicalInstanceShift lexicalInstanceSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2 (exact_MatrixScratchParser)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsOpenTargetsV1 (fAbsLambdaTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeFAbsImageColumnsProofV1 (exact_OpenFAbsImageColumnsReplay)
open Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalScopeProofV1
  (fAbsPhysicalImageRename fAbsImageColumnsRename)
open Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1 (exact_OpenFAbsRelativeQueries)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageColumnTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)

attribute [local irreducible] programGraph lexicalInstanceShift lexicalInstanceSyntax boundInstance

set_option maxHeartbeats 320000 in
theorem exact_OpenFAbsMatrixPhysicalFinish : OpenFAbsMatrixPhysicalFinish := by
  intro F Decl TV HV B α Γ arg depth f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton
    q r left right nextBs nextEs nextLiftedBs nextLiftedEs nextFullEs goal H M typedArg physical leftColumn rightColumn columns use
  let V := lexicalInstanceSyntax F Decl TV HV
  let R := matrixArgumentValue matrixShiftBound
  let P := scratchMap (matrixScratchEntry M)
  let qs : Fin 5 → Program 3 := ![R,R,P,P,P]
  let xs : Fin 5 → Fin 3 → OTerm α := ![
    ![suc z,z,nextBs],![suc z,z,nextEs],
    ![old,arg,depth],![parsed,arg,suc depth],![joined,arg,suc depth] ]
  refine exact_OpenFAbsRelativeQueries 3 5 qs B α Γ xs goal ?_
  intro β j Δ ys keep held
  let a := arg.relabel j
  let d := depth.relabel j
  let f' := f.relabel j
  let m := dom.relabel j
  let c := cod.relabel j
  let k := label.relabel j
  let b := nextBs.relabel j
  let e := nextEs.relabel j
  let l := nextLiftedBs.relabel j
  let x := nextLiftedEs.relabel j
  let y := nextFullEs.relabel j
  have frame := fAbsPhysicalImageRename f dom cod label bs es liftedBs liftedEs fullEs old parsed joined singleton q r
    j Δ keep physical
  have paid := fAbsImageColumnsRename M arg depth bs es liftedBs liftedEs fullEs nextBs nextEs nextLiftedBs
    nextLiftedEs nextFullEs j Δ keep columns
  have bShift : D B Δ (matrixColumnReport false matrixShiftBound (suc z) z b (ys 0)) := by
    change D B Δ (programGraph R (ys 0) ![suc z,z,b])
    have atB := held 0
    change D B Δ (programGraph R (ys 0) (fun i => ((![suc z,z,nextBs] : Fin 3 → OTerm α) i).relabel j)) at atB
    simpa only [tripleInputsRename,sucRelabel,zRelabel] using atB
  have eShift : D B Δ (matrixColumnReport false matrixShiftBound (suc z) z e (ys 1)) := by
    change D B Δ (programGraph R (ys 1) ![suc z,z,e])
    have atE := held 1
    change D B Δ (programGraph R (ys 1) (fun i => ((![suc z,z,nextEs] : Fin 3 → OTerm α) i).relabel j)) at atE
    simpa only [tripleInputsRename,sucRelabel,zRelabel] using atE
  have eParse : D B Δ (parserGraph (suc (ys 2)) e) := by
    have read := held 2
    change D B Δ (programGraph P (ys 2) (fun i => ((![old,arg,depth] : Fin 3 → OTerm α) i).relabel j)) at read
    simp only [tripleInputsRename] at read
    exact (exact_MatrixScratchParser M B β Δ (es.relabel j) a d (old.relabel j) e (ys 2)
      (andI frame.sourceParse paid.sourceExtras)).mp read
  have xParse : D B Δ (parserGraph (suc (ys 3)) x) := by
    have read := held 3
    change D B Δ (programGraph P (ys 3) (fun i => ((![parsed,arg,suc depth] : Fin 3 → OTerm α) i).relabel j)) at read
    simp only [tripleInputsRename,sucRelabel] at read
    exact (exact_MatrixScratchParser M B β Δ (liftedEs.relabel j) a (suc d) (parsed.relabel j) x (ys 3)
      (andI frame.liftedParse paid.liftedExtras)).mp read
  have yParse : D B Δ (parserGraph (suc (ys 4)) y) := by
    have read := held 4
    change D B Δ (programGraph P (ys 4) (fun i => ((![joined,arg,suc depth] : Fin 3 → OTerm α) i).relabel j)) at read
    simp only [tripleInputsRename,sucRelabel] at read
    exact (exact_MatrixScratchParser M B β Δ (fullEs.relabel j) a (suc d) (joined.relabel j) y (ys 4)
      (andI frame.wholeParse paid.wholeExtras)).mp read
  have knownArg : D B Δ (unary V (suc z) a) := by
    simpa only [unaryRename,sucRelabel,zRelabel] using renameInto typedArg j Δ keep
  have inLeft : D B Δ (matrixColumnReport true M a d (q.relabel j) (left.relabel j)) := by
    simpa only [matrixColumnReportRename] using renameInto leftColumn j Δ keep
  have inRight : D B Δ (matrixColumnReport true M a d (r.relabel j) (right.relabel j)) := by
    simpa only [matrixColumnReportRename] using renameInto rightColumn j Δ keep
  have leftExact := exchangeImageColumnTape true M a d (q.relabel j)
    (labelOutput f' (rawCons m c) (suc k) (bs.relabel j) (es.relabel j)) (left.relabel j) frame.source inLeft
  have rightExact := exchangeImageColumnTape true M a d (r.relabel j)
    (fAbsLambdaTerm f' m c k (liftedBs.relabel j) (fullEs.relabel j)) (right.relabel j) frame.target inRight
  have output := exact_OpenFAbsImageColumnsReplay F Decl TV HV B β Δ a d f' m c k
    (bs.relabel j) (es.relabel j) (liftedBs.relabel j) (liftedEs.relabel j) (fullEs.relabel j)
    (parsed.relabel j) (joined.relabel j) (singleton.relabel j) (left.relabel j) (right.relabel j)
    b e l x y (ys 0) (ys 1) (ys 2) (ys 3) (ys 4)
    knownArg frame.shiftBase frame.shiftExtras frame.liftedParse frame.wholeParse frame.binder frame.splice
    leftExact rightExact paid bShift eShift eParse xParse yParse
  exact use β j Δ b e l x y (ys 2) (ys 3) (ys 4) keep output

#print axioms exact_OpenFAbsMatrixPhysicalFinish

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsMatrixPhysicalFinishProofV1
