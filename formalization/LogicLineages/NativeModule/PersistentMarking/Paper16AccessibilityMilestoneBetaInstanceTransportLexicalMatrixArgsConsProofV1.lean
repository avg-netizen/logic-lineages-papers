module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixArgsConsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedArgsConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixArgsConsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename parserRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1 (lexicalMatrixBelowRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalTypeTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1 (exact_OpenLexicalArgsConsSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedArgsConsProofV1 (exact_OpenLexicalTypedArgsCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairProofV1 (exact_OpenLexicalMatrixPair)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1 (exact_OpenLexicalMatrixResultTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsProofV1 (exact_MatrixProjectedCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixArgsConsTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 700000 in
theorem exact_OpenLexicalMatrixArgsCons : OpenLexicalMatrixArgsCons := by
  intro s F Decl DA R TV HV C G B α Γ input depth src dst head tail ty parsed out A
    earlier frame parse source observed
  let goal := lexicalReport A dst out ty
  apply exact_OpenLexicalArgsConsSource s F Decl DA R TV HV B α Γ src head tail ty goal source
  intro β j Δ t u keep tyEq typedHead typedTail
  let h := head.relabel j
  let p := tail.relabel j
  let x := src.relabel j
  let y := dst.relabel j
  let a := input.relabel j
  let d := depth.relabel j
  have rank := renameInto earlier j Δ keep
  have context := renameInto frame j Δ keep
  have destination := renameInto parse j Δ keep
  simp only [lexicalMatrixBelowRename,rawConsRename] at rank
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at context
  simp only [parserRename,sucRelabel] at destination
  have strict := exact_OpenRawConsBounds B β Δ h p
  apply exact_OpenLexicalMatrixPair s F Decl DA R TV HV C G true false B β Δ
    (rawCons h p) h p a d x y t u (parsed.relabel j) (goal.relabel j)
    strict.1 strict.2 rank context destination typedHead typedTail
  intro γ k Ξ mappedHead mappedTail keep' runHead runTail typeHead typeTail
  let m := k ∘ j
  let y' := dst.relabel m
  let t' := t.relabel k
  let u' := u.relabel k
  let raw' := rawCons (head.relabel m) (tail.relabel m)
  let expected := rawCons mappedHead mappedTail
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ keep' (f.relabel j) (keep f mem)
  have actual := renameInto observed m Ξ retain
  simp only [matrixColumnReportRename,rawConsRename] at actual
  have typeEq := renameInto tyEq k Ξ keep'
  simp only [eqnRelabel,rawConsRename,Term.relabel_relabel] at typeEq
  simp only [h,p,a,d,Term.relabel_relabel] at runHead runTail
  simp only [y,Term.relabel_relabel] at typeHead typeTail
  have emitted := exact_MatrixProjectedCons G B γ Ξ (input.relabel m) (depth.relabel m)
    (head.relabel m) (tail.relabel m) mappedHead mappedTail runHead runTail
  have rebuilt := exact_OpenLexicalTypedArgsCons s F Decl DA R TV HV B γ Ξ y' mappedHead mappedTail t' u'
    typeHead typeTail
  have typed := exact_OpenLexicalTypeTransport A B γ Ξ y' expected (rawCons t' u')
    (ty.relabel m) (typeEq.map symm) rebuilt
  simp only [goal,lexicalReportRename,Term.relabel_relabel]
  exact exact_OpenLexicalMatrixResultTransport A G false B γ Ξ raw' (input.relabel m) (depth.relabel m)
    y' (ty.relabel m) expected (out.relabel m) emitted actual typed

#print axioms exact_OpenLexicalMatrixArgsCons

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixArgsConsProofV1
