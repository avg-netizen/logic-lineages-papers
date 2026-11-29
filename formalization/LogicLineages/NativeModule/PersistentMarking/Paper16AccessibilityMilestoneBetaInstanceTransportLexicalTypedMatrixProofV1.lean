module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPackedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixInputProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixAtomsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixArgsConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverRefinedValidityCasesProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro andLeft andRight)
open ID1Completion.InternalApplicationValidityStackAppendInductionCoreProof (withHyp)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverSelectedValidityTargets (layout)
open NumberedWindowInternalCoverRefinedValidityCasesProof (exact_OpenCoverOriginalHeaderCases)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename quadInputsRename)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (structuralSyntax structuralArgsSyntax)
open Paper16AccessibilityMilestoneStructuralStackAdmissionShapeProofV1 (exact_GuardHeaders exact_GuardArgumentCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1
  (typedTermPrograms typedArgsPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixPackedProofV1 (exact_OpenLexicalMatrixPacked)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixArgsConsProofV1 (exact_OpenLexicalMatrixArgsCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixAtomsProofV1 (exact_OpenLexicalMatrixAtoms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixInputProofV1 (exact_OpenLexicalMatrixInputRetape)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixScopeProofV1
  (lexicalMatrixBelowRename exact_LexicalMatrixBodyIntro exact_LexicalMatrixInduction)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

set_option maxHeartbeats 820000 in
private theorem termStep (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3)
    (push : OpenLexicalMatrixContextPush C)
    (bound : OpenLexicalMatrixBoundPolicy (typedTermPrograms s F Decl DA R TV HV) C G)
    (input depth src dst raw ty parsed out : OTerm α)
    (prior : D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw))
    (frame : D B Γ (matrixContextAt C input depth src dst))
    (parse : D B Γ (parserGraph (suc parsed) dst))
    (source : D B Γ (lexicalReport (typedTermPrograms s F Decl DA R TV HV) src raw ty))
    (observed : D B Γ (matrixColumnReport true G input depth raw out)) :
    D B Γ (lexicalReport (typedTermPrograms s F Decl DA R TV HV) dst out ty) := by
  let P := typedTermPrograms s F Decl DA R TV HV
  let Ann := annType F Decl
  let S := structuralSyntax Ann TV HV
  let goal := lexicalReport P dst out ty
  apply exact_OpenLexicalIntrinsicCases B α Γ P.syntaxGuard P.annotation P.admission P.requirements
    src raw ty goal source
  intro β j Δ _ _ keep data
  let q := raw.relabel j
  have headers := exact_GuardHeaders Ann TV HV (constantOne 1) B β Δ q data.1
  apply exact_OpenCoverOriginalHeaderCases S layout B β Δ q (goal.relabel j)
    (by simpa only [unary,P,S,q,Ann,typedTermPrograms] using data.1) headers
  intro tag arity inLayout γ k Ξ fields stay length _ equal _ _
  let m := k ∘ j
  let original := raw.relabel m
  let shape := rawCons (numeral tag) (packedBody fields)
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (keep f mem)
  have rule := renameInto prior m Ξ retain
  have context := renameInto frame m Ξ retain
  have destination := renameInto parse m Ξ retain
  have start := renameInto source m Ξ retain
  have finish := renameInto observed m Ξ retain
  simp only [lexicalMatrixBelowRename] at rule
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at context
  simp only [parserRename,sucRelabel] at destination
  simp only [lexicalReportRename] at start
  simp only [matrixColumnReportRename] at finish
  have atShape := exact_OpenLexicalMatrixInputRetape s F Decl DA R TV HV C G true B γ Ξ original shape
    (input.relabel m) (depth.relabel m) (src.relabel m) (ty.relabel m) (out.relabel m)
    (by simpa only [q,Term.relabel_relabel] using equal) rule start finish
  simp only [goal,lexicalReportRename,Term.relabel_relabel]
  exact exact_OpenLexicalMatrixPacked s F Decl DA R TV HV C G push bound B γ Ξ tag arity fields
    (input.relabel m) (depth.relabel m) (src.relabel m) (dst.relabel m) (ty.relabel m)
    (parsed.relabel m) (out.relabel m) inLayout length atShape.1 context destination atShape.2.1 atShape.2.2

set_option maxHeartbeats 820000 in
private theorem argsStep (s : Settings) (F Decl DA R TV HV : Program 1) (C : Program 4) (G : Program 3)
    (input depth src dst raw ty parsed out : OTerm α)
    (prior : D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw))
    (frame : D B Γ (matrixContextAt C input depth src dst))
    (parse : D B Γ (parserGraph (suc parsed) dst))
    (source : D B Γ (lexicalReport (typedArgsPrograms s F Decl DA R TV HV) src raw ty))
    (observed : D B Γ (matrixColumnReport false G input depth raw out)) :
    D B Γ (lexicalReport (typedArgsPrograms s F Decl DA R TV HV) dst out ty) := by
  let A := typedArgsPrograms s F Decl DA R TV HV
  let Ann := annType F Decl
  let goal := lexicalReport A dst out ty
  apply exact_OpenLexicalIntrinsicCases B α Γ A.syntaxGuard A.annotation A.admission A.requirements
    src raw ty goal source
  intro β j Δ _ _ keep data
  let q := raw.relabel j
  let a := input.relabel j
  let n := depth.relabel j
  let x := src.relabel j
  let y := dst.relabel j
  let t := ty.relabel j
  let p := parsed.relabel j
  let u := out.relabel j
  have rule := renameInto prior j Δ keep
  have context := renameInto frame j Δ keep
  have destination := renameInto parse j Δ keep
  have start := renameInto source j Δ keep
  have finish := renameInto observed j Δ keep
  simp only [lexicalMatrixBelowRename] at rule
  simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at context
  simp only [parserRename,sucRelabel] at destination
  simp only [lexicalReportRename] at start
  simp only [matrixColumnReportRename] at finish
  apply exact_GuardArgumentCases Ann TV HV (constantOne 1) B β Δ q (goal.relabel j) data.1
  · let H := eqn q z
    have equal : D B (H :: Δ) H := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have opened := exact_OpenLexicalMatrixInputRetape s F Decl DA R TV HV C G false B β (H :: Δ)
      q z a n x t u equal (withHyp rule H) (withHyp start H) (withHyp finish H)
    simp only [goal,lexicalReportRename]
    exact (exact_OpenLexicalMatrixAtoms s F Decl DA R TV HV G B β (H :: Δ) a n x y p u
      (withHyp destination H)).2.2 t opened.2.1 opened.2.2
  · intro γ k Ξ head tail stay equal _
    have earlier := renameInto rule k Ξ stay
    have context' := renameInto context k Ξ stay
    have parse' := renameInto destination k Ξ stay
    have source' := renameInto start k Ξ stay
    have output' := renameInto finish k Ξ stay
    simp only [lexicalMatrixBelowRename] at earlier
    simp only [matrixContextAt,programRename,quadInputsRename,sucRelabel,zRelabel] at context'
    simp only [parserRename,sucRelabel] at parse'
    simp only [lexicalReportRename] at source'
    simp only [matrixColumnReportRename] at output'
    have opened := exact_OpenLexicalMatrixInputRetape s F Decl DA R TV HV C G false B γ Ξ (q.relabel k)
      (rawCons head tail) (a.relabel k) (n.relabel k) (x.relabel k) (t.relabel k) (u.relabel k)
      equal earlier source' output'
    simp only [goal,lexicalReportRename]
    exact exact_OpenLexicalMatrixArgsCons s F Decl DA R TV HV C G B γ Ξ
      (a.relabel k) (n.relabel k) (x.relabel k) (y.relabel k) head tail (t.relabel k)
      (p.relabel k) (u.relabel k) opened.1 context' parse' opened.2.1 opened.2.2

private theorem hereditaryStep (s : Settings) (F Decl DA R TV HV : Program 1)
    (C : Program 4) (G : Program 3) (push : OpenLexicalMatrixContextPush C)
    (bound : OpenLexicalMatrixBoundPolicy (typedTermPrograms s F Decl DA R TV HV) C G)
    (raw : OTerm α) (earlier : D B Γ (lexicalMatrixBelow s F Decl DA R TV HV C G raw)) :
    D B Γ (lexicalMatrixAt s F Decl DA R TV HV C G raw) := by
  have branch (column : Bool) : D B Γ (ID1Completion.InternalClosedPrograms.allBlock
      (lexicalMatrixBody (matrixLexicalPrograms s F Decl DA R TV HV column) C G column raw)) := by
    apply exact_LexicalMatrixBodyIntro (matrixLexicalPrograms s F Decl DA R TV HV column) C G column raw
    intro β j Δ v keep
    let P := matrixLexicalPrograms s F Decl DA R TV HV column
    let q := raw.relabel j
    let premise := matrixContextAt C (v 0) (v 1) (v 2) (v 3) ⊓
      (parserGraph (suc (v 5)) (v 3) ⊓
        (lexicalReport P (v 2) q (v 4) ⊓ matrixColumnReport column G (v 0) (v 1) q (v 6)))
    have data : D B (premise :: Δ) premise := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have prior := renameInto earlier j Δ keep
    simp only [lexicalMatrixBelowRename] at prior
    have h := withHyp prior premise
    have done : D B (premise :: Δ) (lexicalReport P (v 3) (v 6) (v 4)) := by
      cases column
      · exact argsStep s F Decl DA R TV HV C G (v 0) (v 1) (v 2) (v 3) q (v 4) (v 5) (v 6)
          h (andLeft data) (andLeft (andRight data)) (andLeft (andRight (andRight data)))
          (andRight (andRight (andRight data)))
      · exact termStep s F Decl DA R TV HV C G push bound (v 0) (v 1) (v 2) (v 3) q (v 4) (v 5) (v 6)
          h (andLeft data) (andLeft (andRight data)) (andLeft (andRight (andRight data)))
          (andRight (andRight (andRight data)))
    exact done.map Derivation.implicationIntroduction
  exact andIntro (branch true) (branch false)

theorem exact_OpenLexicalTypedMatrix : OpenLexicalTypedMatrix := by
  intro s F Decl DA R TV HV C G push bound B α Γ raw
  exact exact_LexicalMatrixInduction s F Decl DA R TV HV C G
    (fun B α Γ q prior => hereditaryStep s F Decl DA R TV HV C G push bound q prior) raw

#print axioms exact_OpenLexicalTypedMatrix

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedMatrixProofV1
