module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename parserRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (exact_MatrixColumnReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1
  (exact_LexicalMatrixAtUse exact_LexicalMatrixEarlier lexicalMatrixBelowRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalMatrixPoint : OpenLexicalMatrixPoint := by
  intro s F Decl DA R TV HV C G term B α Γ raw input depth src dst ty parsed out P
    proof frame parse source matrix
  obtain ⟨point⟩ := exact_LexicalMatrixAtUse s F Decl DA R TV HV C G term raw
    ![input,depth,src,dst,ty,parsed,out] proof
  obtain ⟨inputReports⟩ := andIntro frame (andIntro parse (andIntro source matrix))
  exact ⟨Derivation.implicationElimination point inputReports⟩

set_option maxHeartbeats 590000 in
theorem exact_OpenLexicalMatrixChild : OpenLexicalMatrixChild := by
  intro s F Decl DA R TV HV C G term B α Γ raw child input depth src dst ty parsed goal P
    smaller earlier frame parse source next
  apply exact_MatrixColumnReports term G B α Γ input depth child goal
  intro β j Δ out keep actual
  have smaller' := renameInto smaller j Δ keep
  have earlier' := renameInto earlier j Δ keep
  have frame' := renameInto frame j Δ keep
  have parse' := renameInto parse j Δ keep
  have source' := renameInto source j Δ keep
  simp only [orderRename] at smaller'
  simp only [lexicalMatrixBelowRename] at earlier'
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at frame'
  simp only [parserRename,sucRelabel] at parse'
  simp only [lexicalReport,lexicalWindowReport,graph2Rename,sucRelabel] at source'
  have childProof := exact_LexicalMatrixEarlier s F Decl DA R TV HV C G (raw.relabel j)
    (child.relabel j) smaller' earlier'
  have result := exact_OpenLexicalMatrixPoint s F Decl DA R TV HV C G term B β Δ
    (child.relabel j) (input.relabel j) (depth.relabel j) (src.relabel j) (dst.relabel j)
    (ty.relabel j) (parsed.relabel j) out childProof frame' parse' source' actual
  exact next β j Δ out keep actual result

#print axioms exact_OpenLexicalMatrixPoint
#print axioms exact_OpenLexicalMatrixChild

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildProofV1
