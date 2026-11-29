module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename unaryRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename parserRename)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackContextParserProofV1 (exact_ParsedContextPush)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (LexicalPrograms lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaIntroProofV1 (exact_OpenLexicalTypedLambdaIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1 (lexicalWindowReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1 (lexicalMatrixBelowRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixChildProofV1 (exact_OpenLexicalMatrixChild)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
  (exact_OpenLexicalMatrixResultTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaTargetsV1
  (StructuralStatic LexicalBinderGuards)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalStructuralLambdaProofV1
  (exact_OpenLexicalStructuralLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationHeadsProofV1 (exact_CancellationFieldRank)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionLambdaProofV1 (exact_MatrixProjectedLambda)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem lexicalReportRename {β : Type} (P : LexicalPrograms) (ctx raw ty : OTerm α)
    (j : α → β) : (lexicalReport P ctx raw ty).relabel j =
      lexicalReport P (ctx.relabel j) (raw.relabel j) (ty.relabel j) := by
  simp only [lexicalReport,lexicalWindowReport,graph2Rename,sucRelabel]

private theorem binderGuardRename {β : Type} (s : Settings) (TV : Program 1)
    (dom cod : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (guards : LexicalBinderGuards s TV B Γ dom cod) :
    LexicalBinderGuards s TV B Δ (dom.relabel j) (cod.relabel j) := by
  have valid := renameInto guards.1 j Δ keep
  have arrow := renameInto guards.2 j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel,rawConsRename] at valid arrow
  exact ⟨valid,arrow⟩

private theorem formDestination (s : Settings) (F Decl DA R TV HV : Program 1)
    (ctx dom child cod parsed : OTerm α)
    (guards : LexicalBinderGuards s TV B Γ dom cod)
    (parse : D B Γ (parserGraph (suc parsed) ctx))
    (typed : D B Γ (lexicalReport (typedTermPrograms s F Decl DA R TV HV)
      (rawCons dom ctx) child cod)) :
    D B Γ (lexicalReport (typedTermPrograms s F Decl DA R TV HV) ctx (lambdaTerm dom child)
      (rawCons dom cod)) := by
  let P := typedTermPrograms s F Decl DA R TV HV
  apply exact_OpenLexicalIntrinsicCases B α Γ P.syntaxGuard P.annotation P.admission P.requirements
    (rawCons dom ctx) child cod (lexicalReport P ctx (lambdaTerm dom child) (rawCons dom cod)) typed
  intro β j Δ _ _ keep data
  have parse' := renameInto parse j Δ keep
  simp only [parserRename,sucRelabel] at parse'
  let d := dom.relabel j
  let b := child.relabel j
  let c := cod.relabel j
  let k := ctx.relabel j
  have bodyStatic : StructuralStatic s F Decl TV HV B Δ b c :=
    ⟨data.1,data.2.1,data.2.2.1⟩
  have binder := binderGuardRename s TV dom cod j Δ keep guards
  have parent := (exact_OpenLexicalStructuralLambda s F Decl TV HV B β Δ d b c bodyStatic.2.2).mpr
    ⟨binder,bodyStatic⟩
  have body := renameInto typed j Δ keep
  simp only [lexicalReportRename,rawConsRename] at body
  simp only [lexicalReportRename,lambdaRename,rawConsRename]
  exact exact_OpenLexicalTypedLambdaIntro R P.syntaxGuard P.annotation P.admission (annArgs F Decl) DA
    B β Δ k d b c (parsed.relabel j) parent parse' body

set_option maxHeartbeats 720000 in
theorem exact_OpenLexicalMatrixLambdaImage : OpenLexicalMatrixLambdaImage := by
  intro s F Decl DA R TV HV C G push B α Γ input depth src dst dom body cod parsed out
    P earlier context parse guards typed observed
  let goal := lexicalReport P dst out (rawCons dom cod)
  apply exact_ParsedContextPush B α Γ dom dst parsed goal parse
  intro β j Δ extended keep destination
  let i := input.relabel j
  let n := depth.relabel j
  let x := src.relabel j
  let y := dst.relabel j
  let d := dom.relabel j
  let b := body.relabel j
  let c := cod.relabel j
  have h := renameInto earlier j Δ keep
  have ctx := renameInto context j Δ keep
  have hb := renameInto typed j Δ keep
  simp only [lexicalMatrixBelowRename,lambdaRename] at h
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at ctx
  simp only [lexicalReportRename,rawConsRename] at hb
  have pushed := push B β Δ i n x y d ctx
  have smaller : D B Δ (ID1Completion.InternalOriginalOrderSyntaxProof.ltF b (lambdaTerm d b)) :=
    exact_CancellationFieldRank 2 b [d,b] (by simp)
  apply exact_OpenLexicalMatrixChild s F Decl DA R TV HV C G true B β Δ (lambdaTerm d b) b
    i (suc n) (rawCons d x) (rawCons d y) c extended (goal.relabel j) smaller h pushed destination hb
  intro γ k Ξ mapped keep' childRun childType
  let d' := d.relabel k
  let c' := c.relabel k
  let y' := y.relabel k
  let b' := b.relabel k
  let n' := n.relabel k
  let i' := i.relabel k
  have parser' := renameInto (renameInto parse j Δ keep) k Ξ keep'
  have observed' := renameInto (renameInto observed j Δ keep) k Ξ keep'
  simp only [parserRename,sucRelabel] at parser'
  simp only [matrixColumnReportRename,lambdaRename] at observed'
  simp only [sucRelabel,rawConsRename] at childRun childType
  have binder := binderGuardRename s TV d c k Ξ keep' (binderGuardRename s TV dom cod j Δ keep guards)
  have parentType := formDestination s F Decl DA R TV HV y' d' mapped c'
    ((parsed.relabel j).relabel k) binder parser' childType
  have parentRun := exact_MatrixProjectedLambda G i' n' d' b' mapped childRun
  simp only [goal,lexicalReportRename,rawConsRename]
  exact exact_OpenLexicalMatrixResultTransport P G true B γ Ξ (lambdaTerm d' b') i' n'
    y' (rawCons d' c') (lambdaTerm d' mapped) ((out.relabel j).relabel k) parentRun observed' parentType

#print axioms lexicalReportRename
#print axioms exact_OpenLexicalMatrixLambdaImage

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
