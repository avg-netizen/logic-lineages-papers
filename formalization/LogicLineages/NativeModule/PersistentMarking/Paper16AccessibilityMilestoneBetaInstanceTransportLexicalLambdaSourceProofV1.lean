module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaBodyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationLambdaTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
  (lexicalWindowReport lexicalIntrinsicBase)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaBodyProofV1 (exact_OpenLexicalTypedLambdaBody)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaTargetsV1 (LexicalBinderGuards)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaProofV1 (exact_OpenLexicalStructuralLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalTypeTransport : OpenLexicalTypeTransport := by
  intro P B α Γ ctx raw ty ty' equal typed
  unfold lexicalReport lexicalWindowReport graph2 at typed ⊢
  exact outputTransport (lexicalIntrinsicBase P.syntaxGuard P.annotation P.admission P.requirements)
    (suc ty) (suc ty') (Fin.cons ctx (Fin.cons raw Fin.elim0)) (equal.map congSuc) typed

set_option maxHeartbeats 640000 in
theorem exact_OpenLexicalLambdaSource : OpenLexicalLambdaSource := by
  intro s F Decl DA R TV HV B α Γ ctx dom body ty goal P source use
  let Ann := annType F Decl
  apply programCases Ann ![body] goal
  intro β j Δ cod keep guessedCod
  simp only [inputsRename] at guessedCod
  let x := ctx.relabel j
  let d := dom.relabel j
  let b := body.relabel j
  let t := ty.relabel j
  have typed := renameInto source j Δ keep
  simp only [lexicalReportRename,lambdaRename] at typed
  apply exact_OpenLexicalIntrinsicCases B β Δ P.syntaxGuard P.annotation P.admission P.requirements
    x (lambdaTerm d b) t (goal.relabel j) typed
  intro γ k Ξ _ _ keep' rows
  let d' := d.relabel k
  let b' := b.relabel k
  let c' := cod.relabel k
  let x' := x.relabel k
  let t' := t.relabel k
  have codAnn := renameInto guessedCod k Ξ keep'
  simp only [programRename,inputsRename] at codAnn
  have parentAnn := exact_AnnotationLambdaTerm F Decl B γ Ξ d' b' c' codAnn
  have reported := rows.2.2.1
  simp only [lambdaRename] at reported
  have same := valueUnique Ann t' (rawCons d' c') ![lambdaTerm d' b'] reported parentAnn
  have valid := rows.1
  have live := rows.2.1
  simp only [lambdaRename] at valid live
  obtain ⟨guards,childStatic⟩ := (exact_OpenLexicalStructuralLambda s F Decl TV HV B γ Ξ d' b' c' codAnn).mp
    ⟨valid,live,parentAnn⟩
  have old := renameInto typed k Ξ keep'
  simp only [lexicalReportRename,lambdaRename] at old
  have canonical := exact_OpenLexicalTypeTransport P B γ Ξ x' (lambdaTerm d' b') t' (rawCons d' c') same old
  have child := exact_OpenLexicalTypedLambdaBody R P.syntaxGuard P.annotation P.admission (annArgs F Decl) DA
    B γ Ξ x' d' b' c' childStatic canonical
  have retain : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ keep' (f.relabel j) (keep f mem)
  rw [formulaRelabelComposition]
  apply use γ (k ∘ j) Ξ c' retain
  · simpa only [d',d,t',t,Term.relabel_relabel] using same
  · simpa only [d',d,Term.relabel_relabel] using guards
  · simpa only [lexicalReport,P,typedTermPrograms,d',d,b',b,x',x,Term.relabel_relabel] using child

#print axioms exact_OpenLexicalTypeTransport
#print axioms exact_OpenLexicalLambdaSource

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
