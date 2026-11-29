module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaBodyProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaChildProofV1 (exact_OpenLexicalLambdaRequirementChild)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBinderWindowProofV1 (exact_OpenLexicalBinderWindow)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1

attribute [local irreducible] programGraph

theorem exact_LexicalStaticTermRename {B : Positive (Fin 1)} {α β : Type}
    {Γ : List (Formula α)} {Δ : List (Formula β)}
    (V Ann Adm : Program 1) (raw ty : OTerm α) (j : α → β)
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ)
    (reports : LexicalStaticTermReports B Γ V Ann Adm raw ty) :
    LexicalStaticTermReports B Δ V Ann Adm (raw.relabel j) (ty.relabel j) := by
  obtain ⟨rawValid,rawAdmission,annotation⟩ := reports
  have s := renameInto rawValid j Δ keep
  have a := renameInto rawAdmission j Δ keep
  have t := renameInto annotation j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at s a t
  exact ⟨s,a,t⟩

set_option maxHeartbeats 720000 in
theorem exact_OpenLexicalTypedLambdaBody : OpenLexicalTypedLambdaBody := by
  intro F V Ann Adm AnnArgs DeclArgs B α Γ ctx dom body cod Req stat parent
  let goal := lexicalWindowReport V Ann Adm Req (rawCons dom ctx) body cod
  apply exact_OpenLexicalIntrinsicCases B α Γ V Ann Adm Req ctx (lambdaTerm dom body)
    (rawCons dom cod) goal parent
  intro β j Δ parsed need keep reports
  have parentReq : D B Δ (unary Req (suc need) (lambdaTerm (dom.relabel j) (body.relabel j))) := by
    simpa only [lambdaRename] using reports.2.2.2.1
  apply exact_OpenLexicalLambdaRequirementChild F Ann AnnArgs DeclArgs B β Δ
    (dom.relabel j) (body.relabel j) need (goal.relabel j) parentReq
  intro γ k Θ old stay childRun discharge
  let n := k ∘ j
  have survives : ∀ f ∈ Γ, f.relabel n ∈ Θ := by
    intro f mem
    simpa only [n,formulaRelabelComposition] using stay _ (keep f mem)
  have parse' := renameInto reports.2.2.2.2.1 k Θ stay
  have hold' := renameInto reports.2.2.2.2.2 k Θ stay
  simp only [parserRename,sucRelabel,Term.relabel_relabel] at parse'
  simp only [requirementsHold,graph2Rename,sucRelabel,zRelabel,Term.relabel_relabel] at hold'
  simp only [Term.relabel_relabel] at childRun discharge
  obtain ⟨valid,admittedRaw,annotation⟩ :=
    exact_LexicalStaticTermRename V Ann Adm body cod n survives stat
  simp only [goal,formulaRelabelComposition,lexicalWindowReport,graph2Rename,rawConsRename,
    sucRelabel,Term.relabel_relabel]
  exact exact_OpenLexicalBinderWindow B γ Θ V Ann Adm Req (ctx.relabel n) (dom.relabel n)
    (body.relabel n) (cod.relabel n) (parsed.relabel k) old (need.relabel k)
    valid admittedRaw annotation childRun parse' discharge hold'

#print axioms exact_LexicalStaticTermRename
#print axioms exact_OpenLexicalTypedLambdaBody

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaBodyProofV1
