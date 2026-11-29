module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixHeadsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixHeadsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename parserRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1 (lexicalMatrixBelowRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalTypeTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1 (exact_OpenLexicalTypedOrdinarySource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1 (exact_OpenLexicalTypedNumberedSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1
  (exact_OpenLexicalTypedOrdinaryIntro exact_OpenLexicalTypedNumberedIntro
   exact_LexicalHeadReportsRename exact_LexicalNumberedTypeReportsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildProofV1 (exact_OpenLexicalMatrixChild)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairProofV1 (exact_OpenLexicalMatrixPair)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1 (exact_OpenLexicalMatrixResultTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedHeadsProofV1
  (exact_MatrixProjectedOrdinary exact_MatrixProjectedNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1 (exact_CancellationFieldRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixHeadsTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 820000 in
theorem exact_OpenLexicalMatrixOrdinary : OpenLexicalMatrixOrdinary := by
  intro s F Decl DA R TV HV C G B α Γ input depth src dst head args ty parsed out P raw
    earlier frame parse source observed
  let goal := lexicalReport P dst out ty
  apply exact_OpenLexicalTypedOrdinarySource s F Decl DA R TV HV B α Γ src head args ty goal source
  intro β j Δ types keep headData declResult declFields typedArgs
  let h := head.relabel j
  let a := args.relabel j
  let x := src.relabel j
  let y := dst.relabel j
  let i := input.relabel j
  let n := depth.relabel j
  have rank := renameInto earlier j Δ keep
  have context := renameInto frame j Δ keep
  have destination := renameInto parse j Δ keep
  simp only [raw,lexicalMatrixBelowRename,ordinaryRename] at rank
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at context
  simp only [parserRename,sucRelabel] at destination
  have strict := exact_CancellationFieldRank (B := B) (Γ := Δ) 4 a [h,a] (by simp)
  apply exact_OpenLexicalMatrixChild s F Decl DA R TV HV C G false B β Δ
    (ordinaryKey h a) a i n x y types (parsed.relabel j) (goal.relabel j)
    strict rank context destination typedArgs
  intro γ k Ξ mapped keep' childRun childType
  let m := k ∘ j
  let h' := head.relabel m
  let y' := dst.relabel m
  let t' := ty.relabel m
  let raw' := ordinaryKey h' (args.relabel m)
  let expected := ordinaryKey h' mapped
  have retain : ∀ q ∈ Γ, q.relabel m ∈ Ξ := by
    intro q mem
    exact (formulaRelabelComposition j k q) ▸ keep' (q.relabel j) (keep q mem)
  have actual := renameInto observed m Ξ retain
  simp only [raw,matrixColumnReportRename,ordinaryRename] at actual
  have fieldTys := renameInto declFields k Ξ keep'
  have resultTy := renameInto declResult k Ξ keep'
  simp only [unaryRename,Term.relabel_relabel] at fieldTys resultTy
  have admittedHead := exact_LexicalHeadReportsRename s HV h k Ξ keep' headData
  simp only [a,i,n,Term.relabel_relabel] at childRun
  simp only [y,Term.relabel_relabel] at childType
  have emitted := exact_MatrixProjectedOrdinary G B γ Ξ (input.relabel m) (depth.relabel m)
    h' (args.relabel m) mapped childRun
  have rebuilt := exact_OpenLexicalTypedOrdinaryIntro s F Decl DA R TV HV B γ Ξ y' h' mapped
    t' (types.relabel k) (by simpa only [h,Term.relabel_relabel] using admittedHead)
    resultTy fieldTys childType
  simp only [goal,lexicalReportRename,Term.relabel_relabel]
  exact exact_OpenLexicalMatrixResultTransport P G true B γ Ξ raw' (input.relabel m) (depth.relabel m)
    y' t' expected (out.relabel m) emitted actual rebuilt

set_option maxHeartbeats 990000 in
theorem exact_OpenLexicalMatrixNumbered : OpenLexicalMatrixNumbered := by
  intro s F Decl DA R TV HV C G B α Γ input depth src dst head ty mark base extras reported parsed out
    P raw earlier frame parse source observed
  let goal := lexicalReport P dst out reported
  apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ src head ty mark base extras reported goal source
  intro β j Δ fieldTypes extraTypes keep compared headData typeData declFields typedBase typedExtras
  let h := head.relabel j
  let t := ty.relabel j
  let k := mark.relabel j
  let a := base.relabel j
  let b := extras.relabel j
  let x := src.relabel j
  let y := dst.relabel j
  let i := input.relabel j
  let n := depth.relabel j
  have rank := renameInto earlier j Δ keep
  have context := renameInto frame j Δ keep
  have destination := renameInto parse j Δ keep
  simp only [raw,lexicalMatrixBelowRename,numberedRename] at rank
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at context
  simp only [parserRename,sucRelabel] at destination
  have left := exact_CancellationFieldRank (B := B) (Γ := Δ) 5 a [h,t,k,a,b] (by simp)
  have right := exact_CancellationFieldRank (B := B) (Γ := Δ) 5 b [h,t,k,a,b] (by simp)
  apply exact_OpenLexicalMatrixPair s F Decl DA R TV HV C G false false B β Δ
    (numberedTerm h t k a b) a b i n x y fieldTypes extraTypes (parsed.relabel j) (goal.relabel j)
    left right rank context destination typedBase typedExtras
  intro γ l Ξ mappedBase mappedExtras keep' runBase runExtras typeBase typeExtras
  let m := l ∘ j
  let h' := head.relabel m
  let t' := ty.relabel m
  let k' := mark.relabel m
  let y' := dst.relabel m
  let raw' := numberedTerm h' t' k' (base.relabel m) (extras.relabel m)
  let expected := numberedTerm h' t' k' mappedBase mappedExtras
  have retain : ∀ q ∈ Γ, q.relabel m ∈ Ξ := by
    intro q mem
    exact (formulaRelabelComposition j l q) ▸ keep' (q.relabel j) (keep q mem)
  have actual := renameInto observed m Ξ retain
  simp only [raw,matrixColumnReportRename,numberedRename] at actual
  have typeEq := renameInto compared l Ξ keep'
  simp only [eqnRelabel,Term.relabel_relabel] at typeEq
  have fieldTys := renameInto declFields l Ξ keep'
  simp only [unaryRename,Term.relabel_relabel] at fieldTys
  have admissibleHead := exact_LexicalHeadReportsRename s HV h l Ξ keep' headData
  have admissibleType := exact_LexicalNumberedTypeReportsRename s TV t l Ξ keep' typeData
  simp only [a,b,i,n,Term.relabel_relabel] at runBase runExtras
  simp only [y,Term.relabel_relabel] at typeBase typeExtras
  have emitted := exact_MatrixProjectedNumbered G B γ Ξ (input.relabel m) (depth.relabel m)
    h' t' k' (base.relabel m) (extras.relabel m) mappedBase mappedExtras runBase runExtras
  have rebuilt := exact_OpenLexicalTypedNumberedIntro s F Decl DA R TV HV B γ Ξ y' h' t' k'
    mappedBase mappedExtras (fieldTypes.relabel l) (extraTypes.relabel l)
    (by simpa only [h,Term.relabel_relabel] using admissibleHead)
    (by simpa only [t,Term.relabel_relabel] using admissibleType) fieldTys typeBase typeExtras
  have typed := exact_OpenLexicalTypeTransport P B γ Ξ y' expected t'
    (reported.relabel m) (typeEq.map symm) rebuilt
  simp only [goal,lexicalReportRename,Term.relabel_relabel]
  exact exact_OpenLexicalMatrixResultTransport P G true B γ Ξ raw' (input.relabel m) (depth.relabel m)
    y' (reported.relabel m) expected (out.relabel m) emitted actual typed

#print axioms exact_OpenLexicalMatrixOrdinary
#print axioms exact_OpenLexicalMatrixNumbered

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixHeadsProofV1
