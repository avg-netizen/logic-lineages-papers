module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename parserRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1 (matrixContextAt)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildProofV1 (exact_OpenLexicalMatrixChild)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1 (lexicalMatrixBelowRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 590000 in
theorem exact_OpenLexicalMatrixPair : OpenLexicalMatrixPair := by
  intro s F Decl DA R TV HV C G useTermLeft useTermRight B α Γ raw left right input depth src dst
    tyLeft tyRight parsed goal P Q firstBefore lastBefore earlier frame parse typedLeft typedRight use
  apply exact_OpenLexicalMatrixChild s F Decl DA R TV HV C G useTermLeft B α Γ raw left input depth
    src dst tyLeft parsed goal firstBefore earlier frame parse typedLeft
  intro β j Δ l keep leftRun leftType
  have first := renameInto lastBefore j Δ keep
  have smaller := renameInto earlier j Δ keep
  have context := renameInto frame j Δ keep
  have destination := renameInto parse j Δ keep
  have source := renameInto typedRight j Δ keep
  simp only [orderRename] at first
  simp only [lexicalMatrixBelowRename] at smaller
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at context
  simp only [parserRename,sucRelabel] at destination
  simp only [lexicalReportRename] at source
  apply exact_OpenLexicalMatrixChild s F Decl DA R TV HV C G useTermRight B β Δ (raw.relabel j)
    (right.relabel j) (input.relabel j) (depth.relabel j) (src.relabel j) (dst.relabel j)
    (tyRight.relabel j) (parsed.relabel j) (goal.relabel j) first smaller context destination source
  intro γ k Ξ r keep' rightRun rightType
  let m := k ∘ j
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ keep' (f.relabel j) (keep f mem)
  have run := renameInto leftRun k Ξ keep'
  have hovered := renameInto leftType k Ξ keep'
  simp only [matrixColumnReportRename,Term.relabel_relabel] at run
  simp only [lexicalReportRename,Term.relabel_relabel] at hovered
  rw [formulaRelabelComposition]
  exact use γ m Ξ (l.relabel k) r retain run
    (by simpa only [m,Term.relabel_relabel] using rightRun) hovered
    (by simpa only [m,Term.relabel_relabel] using rightType)

#print axioms exact_OpenLexicalMatrixPair

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPairProofV1
