module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFormedNullaryProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierHeadSeedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypeMembershipProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalControlGraphSupportProof (outputTransport programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc symm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename binaryInputsRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open NumberedWindowInternalLiteralTypeMembershipProof (exact_FiniteProgramImageTransfer)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3 (lexicalBase)
open Paper16AccessibilityMilestoneStructuralStackFormedNullaryTargetsV1 (nullaryResultBase)
open Paper16AccessibilityMilestoneStructuralStackFormedNullaryProofV2 (exact_FormedAtHead)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierNonAtomTargetsV1 (earlierSeed)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierHeadSeedProofV1
  (exact_OpenLexicalEarlierOrdinarySeed exact_OpenLexicalEarlierNumberedSeed)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalEarlierGuardsProofV1
  (exact_OpenLexicalFiniteMember exact_OpenLexicalEarlierTypeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedOrdinarySourceProofV1 (exact_OpenLexicalTypedOrdinarySource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1 (exact_OpenLexicalTypedNumberedSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadTargetsV2

attribute [local irreducible] programGraph

set_option maxHeartbeats 510000 in
theorem exact_OpenLexicalFormerOrdinary : OpenLexicalFormerOrdinary := by
  intro s F Decl DA R TV HV resultGrammar B α Γ ctx head args ty parsed P Tg raw parse typed
  let old := nullaryResultBase s (lexicalBase P) Tg
  let goal := programGraph old (suc ty) ![ctx,raw]
  apply exact_OpenLexicalTypedOrdinarySource s F Decl DA R TV HV B α Γ ctx head args ty goal typed
  intro β j Δ _ keep declaration result _ _
  let x := ctx.relabel j
  let h := head.relabel j
  let a := args.relabel j
  let t := ty.relabel j
  have lexical := renameInto typed j Δ keep
  have p := renameInto parse j Δ keep
  simp only [raw,lexicalReportRename,ordinaryRename] at lexical
  simp only [parserRename,sucRelabel] at p
  obtain ⟨headMember⟩ := conjunctionRecover HV (literalMember s.window.2) ![h] declaration.2
  have listed := (exact_OpenLexicalFiniteMember s.window.2 B β Δ h).mp
    ⟨Derivation.conjunctionRight headMember⟩
  have typeListed := exact_FiniteProgramImageTransfer Decl s.window.2 s.types resultGrammar
    B β Δ h t listed result
  have earlier := exact_OpenLexicalEarlierOrdinarySeed s F Decl DA R TV HV Tg B β Δ x h a t
    (parsed.relabel j) lexical p
  simp only [goal,raw,programRename,binaryInputsRename,sucRelabel,ordinaryRename]
  exact (exact_FormedAtHead (B := B) (Γ := Δ) s (lexicalBase P) Tg false x t h [a] rfl).mpr
    ⟨earlier,typeListed⟩

set_option maxHeartbeats 580000 in
theorem exact_OpenLexicalFormerNumbered : OpenLexicalFormerNumbered := by
  intro s inclusion F Decl DA R TV HV B α Γ ctx head ty mark args extras reported parsed P Tg raw parse typed
  let old := nullaryResultBase s (lexicalBase P) Tg
  let seed := earlierSeed (lexicalBase P) Tg
  let goal := programGraph old (suc reported) ![ctx,raw]
  apply exact_OpenLexicalTypedNumberedSource s F Decl DA R TV HV B α Γ ctx head ty mark args extras reported goal typed
  intro β j Δ _ _ keep equal _ types _ _ _
  let x := ctx.relabel j
  let h := head.relabel j
  let t := ty.relabel j
  let k := mark.relabel j
  let a := args.relabel j
  let e := extras.relabel j
  let y := reported.relabel j
  let r := numberedTerm h t k a e
  have lexical := renameInto typed j Δ keep
  have p := renameInto parse j Δ keep
  simp only [raw,lexicalReportRename,numberedRename] at lexical
  simp only [parserRename,sucRelabel] at p
  obtain ⟨known⟩ := conjunctionRecover TV (literalMember s.window.1) ![t] types.2
  have grammar := exact_OpenLexicalEarlierTypeReports s inclusion TV B β Δ t types.1
    ⟨Derivation.conjunctionRight known⟩
  have earlier := exact_OpenLexicalEarlierNumberedSeed s F Decl DA R TV HV Tg B β Δ x h t k a e y
    (parsed.relabel j) lexical p
  have atType := outputTransport seed (suc y) (suc t) ![x,r] (equal.map congSuc) earlier
  have actual : D B Δ (programGraph old (suc t) ![x,r]) :=
    (exact_FormedAtHead (B := B) (Γ := Δ) s (lexicalBase P) Tg true x t h [t,k,a,e] rfl).mpr
      ⟨atType,grammar.grammarMember⟩
  simp only [goal,raw,programRename,binaryInputsRename,sucRelabel,numberedRename]
  exact outputTransport old (suc t) (suc y) ![x,r] (equal.map (fun d => congSuc (symm d))) actual

#print axioms exact_OpenLexicalFormerOrdinary
#print axioms exact_OpenLexicalFormerNumbered

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerHeadProofV1
