module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotLexicalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeLexicalSparseSlotProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Frozen targetfb331d88ff252c0f1c3c9e63df7dc2e1cd5184895c1eba503a2df850299a8943. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotLexicalProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneSharedExchangeLexicalSparseSlotProofV1 (exact_OpenLexicalSparseSlotReplacement)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1 (exact_OpenLexicalTypedOrdinarySource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1 (exact_OpenLexicalTypedNumberedSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1 (exact_OpenLexicalTypedOrdinaryIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1 (exact_OpenLexicalTypedNumberedIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1 (exact_OpenLexicalTypeTransport)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotLexicalTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalConstructorSlotReplacement : OpenLexicalConstructorSlotReplacement := by
  intro s F Decl DA R TV HV B α Γ numbered extras ctx parentTy head writtenTy stamp fixed
    front tail childTy left right args args' Pl parent moved leftTyped rightTyped source first second
  cases numbered
  · change D B Γ (lexicalReport Pl ctx (ordinaryKey head args) parentTy) at source
    change D B Γ (lexicalReport Pl ctx (ordinaryKey head args') parentTy)
    apply exact_OpenLexicalTypedOrdinarySource s F Decl DA R TV HV B α Γ ctx head args parentTy _ source
    intro β j Δ fieldTypes keep headReports declaration argumentDeclaration typedArgs
    have l := renameInto leftTyped j Δ keep
    have r := renameInto rightTyped j Δ keep
    rw [lexicalReportRename] at l r
    have p := renameInto first j Δ keep
    have q := renameInto second j Δ keep
    simp only [programRename,binaryInputsRename,rawConsRename] at p q
    have changed := exact_OpenLexicalSparseSlotReplacement s F Decl DA R TV HV B β Δ
      (ctx.relabel j) (childTy.relabel j) (left.relabel j) (right.relabel j)
      (front.relabel j) (tail.relabel j) (args.relabel j) (args'.relabel j) fieldTypes l r typedArgs p q
    rw [lexicalReportRename,ordinaryRename]
    exact exact_OpenLexicalTypedOrdinaryIntro s F Decl DA R TV HV B β Δ (ctx.relabel j)
      (head.relabel j) (args'.relabel j) (parentTy.relabel j) fieldTypes
      headReports declaration argumentDeclaration changed
  · cases extras
    · change D B Γ (lexicalReport Pl ctx (numberedTerm head writtenTy stamp args fixed) parentTy) at source
      change D B Γ (lexicalReport Pl ctx (numberedTerm head writtenTy stamp args' fixed) parentTy)
      apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ ctx head writtenTy stamp args fixed parentTy _ source
      intro β j Δ fieldTypes extraTypes keep sameTy headReports typeReports argumentDeclaration typedArgs typedFixed
      have l := renameInto leftTyped j Δ keep
      have r := renameInto rightTyped j Δ keep
      rw [lexicalReportRename] at l r
      have p := renameInto first j Δ keep
      have q := renameInto second j Δ keep
      simp only [programRename,binaryInputsRename,rawConsRename] at p q
      have changed := exact_OpenLexicalSparseSlotReplacement s F Decl DA R TV HV B β Δ
        (ctx.relabel j) (childTy.relabel j) (left.relabel j) (right.relabel j)
        (front.relabel j) (tail.relabel j) (args.relabel j) (args'.relabel j) fieldTypes l r typedArgs p q
      have built := exact_OpenLexicalTypedNumberedIntro s F Decl DA R TV HV B β Δ (ctx.relabel j)
        (head.relabel j) (writtenTy.relabel j) (stamp.relabel j) (args'.relabel j) (fixed.relabel j)
        fieldTypes extraTypes headReports typeReports argumentDeclaration changed typedFixed
      rw [lexicalReportRename,numberedRename]
      exact exact_OpenLexicalTypeTransport Pl B β Δ (ctx.relabel j)
        (numberedTerm (head.relabel j) (writtenTy.relabel j) (stamp.relabel j) (args'.relabel j) (fixed.relabel j))
        (writtenTy.relabel j) (parentTy.relabel j) (sameTy.map symm) built
    · change D B Γ (lexicalReport Pl ctx (numberedTerm head writtenTy stamp fixed args) parentTy) at source
      change D B Γ (lexicalReport Pl ctx (numberedTerm head writtenTy stamp fixed args') parentTy)
      apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ ctx head writtenTy stamp fixed args parentTy _ source
      intro β j Δ fieldTypes extraTypes keep sameTy headReports typeReports argumentDeclaration typedFixed typedArgs
      have l := renameInto leftTyped j Δ keep
      have r := renameInto rightTyped j Δ keep
      rw [lexicalReportRename] at l r
      have p := renameInto first j Δ keep
      have q := renameInto second j Δ keep
      simp only [programRename,binaryInputsRename,rawConsRename] at p q
      have changed := exact_OpenLexicalSparseSlotReplacement s F Decl DA R TV HV B β Δ
        (ctx.relabel j) (childTy.relabel j) (left.relabel j) (right.relabel j)
        (front.relabel j) (tail.relabel j) (args.relabel j) (args'.relabel j) extraTypes l r typedArgs p q
      have built := exact_OpenLexicalTypedNumberedIntro s F Decl DA R TV HV B β Δ (ctx.relabel j)
        (head.relabel j) (writtenTy.relabel j) (stamp.relabel j) (fixed.relabel j) (args'.relabel j)
        fieldTypes extraTypes headReports typeReports argumentDeclaration typedFixed changed
      rw [lexicalReportRename,numberedRename]
      exact exact_OpenLexicalTypeTransport Pl B β Δ (ctx.relabel j)
        (numberedTerm (head.relabel j) (writtenTy.relabel j) (stamp.relabel j) (fixed.relabel j) (args'.relabel j))
        (writtenTy.relabel j) (parentTy.relabel j) (sameTy.map symm) built

#print axioms exact_OpenLexicalConstructorSlotReplacement
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorSlotLexicalProofV1
