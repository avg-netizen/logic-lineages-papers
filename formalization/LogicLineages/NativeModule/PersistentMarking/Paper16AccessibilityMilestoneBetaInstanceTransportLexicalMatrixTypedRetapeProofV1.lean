module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionEqualityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphCompositionEqualityProof (graphInputTransport)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl cancelSuc)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
  (lexicalWindowReport lexicalIntrinsicBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1 (exact_OpenLexicalIntrinsicIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsProofV1 (exact_LexicalRequirementsNil)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1 (singletonMatrixValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalResultRetape : OpenLexicalResultRetape := by
  intro P B α Γ ctx x y ty equal typed
  unfold lexicalReport lexicalWindowReport graph2 programGraph at typed ⊢
  apply graphInputTransport B α 2 Γ _ (suc ty) (Fin.cons ctx (Fin.cons x Fin.elim0))
    (Fin.cons ctx (Fin.cons y Fin.elim0)) _ typed
  intro i
  rw [onEquality]
  exact Fin.cases ⟨refl _⟩ (Fin.cases equal (fun q => Fin.elim0 q)) i

theorem exact_OpenLexicalMatrixResultTransport : OpenLexicalMatrixResultTransport := by
  intro P G term B α Γ raw input depth dst ty expected actual known observed typed
  apply exact_OpenLexicalResultRetape P B α Γ dst expected actual ty _ typed
  cases term
  · exact valueUnique (matrixArgumentValue G) expected actual ![input,depth,raw] known observed
  · exact (valueUnique (singletonMatrixValue G) (suc expected) (suc actual)
      ![input,depth,raw] known observed).map cancelSuc

theorem exact_OpenLexicalEmptyRequirementContext : OpenLexicalEmptyRequirementContext := by
  intro P B α Γ src dst raw ty parsed source empty parse
  apply exact_OpenLexicalIntrinsicCases B α Γ P.syntaxGuard P.annotation P.admission P.requirements src raw ty
    (lexicalReport P dst raw ty) source
  intro β j Δ _ _ keep reports
  have empty' := renameInto empty j Δ keep
  have parse' := renameInto parse j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at empty'
  simp only [parserRename,sucRelabel] at parse'
  simp only [lexicalReport,lexicalWindowReport,graph2Rename,sucRelabel]
  exact exact_OpenLexicalIntrinsicIntro B β Δ P.syntaxGuard P.annotation P.admission P.requirements
    (dst.relabel j) (raw.relabel j) (ty.relabel j) (parsed.relabel j) z
    ⟨reports.1,reports.2.1,reports.2.2.1,empty',parse',exact_LexicalRequirementsNil B β Δ _⟩

#print axioms exact_OpenLexicalResultRetape
#print axioms exact_OpenLexicalMatrixResultTransport
#print axioms exact_OpenLexicalEmptyRequirementContext

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
