module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundLeafTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundLeafProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename tripleInputsRename)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardAtoms)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationAtomicTerms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedConstructorsTargetsV1 (typedTermPrograms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaTargetsV1 (LexicalStaticTermReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundSlotProofV1 (exact_OpenLexicalBoundSlot)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundLeafTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_LexicalBoundStaticReindex (s : Settings) (F Decl DA R TV HV : Program 1)
    (ty old new : OTerm α) :
    let P := typedTermPrograms s F Decl DA R TV HV
    LexicalStaticTermReports B Γ P.syntaxGuard P.annotation P.admission (namedTerm 1 ty old) ty →
    LexicalStaticTermReports B Γ P.syntaxGuard P.annotation P.admission (namedTerm 1 ty new) ty := by
  let Ann := annType F Decl
  let T := literalMember s.window.1
  let H := literalMember s.window.2
  let oldSyntax := exact_GuardAtoms Ann TV HV (constantOne 1) B α Γ ty old
  let newSyntax := exact_GuardAtoms Ann TV HV (constantOne 1) B α Γ ty new
  let oldAdmission := exact_GuardAtoms Ann (conjunction TV T) (conjunction HV H) T B α Γ ty old
  let newAdmission := exact_GuardAtoms Ann (conjunction TV T) (conjunction HV H) T B α Γ ty new
  intro P h
  exact ⟨newSyntax.2.1.mpr (oldSyntax.2.1.mp h.1),
    newAdmission.2.1.mpr (oldAdmission.2.1.mp h.2.1),
    (exact_AnnotationAtomicTerms F Decl B α Γ ty new).2.1⟩

set_option maxHeartbeats 630000 in
theorem exact_OpenLexicalBoundLeafRows : OpenLexicalBoundLeafRows := by
  intro s F Decl DA R TV HV B α Γ src ty index P source
  let raw := namedTerm 1 ty index
  let onSource := programGraph slotCheck (suc z) ![index,src,ty]
  constructor
  · apply exact_OpenLexicalIntrinsicCases B α Γ P.syntaxGuard P.annotation P.admission P.requirements
      src raw ty onSource source
    intro β j Δ parsed _ keep data
    let i := index.relabel j
    let t := ty.relabel j
    let x := src.relabel j
    have old := renameInto source j Δ keep
    simp only [lexicalReportRename,namedRename] at old
    have v := data.1
    have a := data.2.1
    have n := data.2.2.1
    simp only [raw,namedRename] at v a n
    simp only [onSource,programRename,tripleInputsRename,sucRelabel,zRelabel]
    exact (exact_OpenLexicalBoundSlot R P.syntaxGuard P.annotation P.admission (annArgs F Decl) DA
      B β Δ x t i parsed ⟨v,a,n⟩ data.2.2.2.2.1).mp old
  · intro dst parsed image parser actual
    let goal := lexicalReport P dst (namedTerm 1 ty image) ty
    apply exact_OpenLexicalIntrinsicCases B α Γ P.syntaxGuard P.annotation P.admission P.requirements
      src raw ty goal source
    intro β j Δ _ _ keep data
    let i := index.relabel j
    let t := ty.relabel j
    let k := image.relabel j
    let y := dst.relabel j
    have oldValid := data.1
    have oldAdmission := data.2.1
    have oldAnnotation := data.2.2.1
    simp only [raw,namedRename] at oldValid oldAdmission oldAnnotation
    have newStatic := exact_LexicalBoundStaticReindex s F Decl DA R TV HV t i k
      ⟨oldValid,oldAdmission,oldAnnotation⟩
    have reports := renameInto parser j Δ keep
    have selected := renameInto actual j Δ keep
    simp only [parserRename,sucRelabel] at reports
    simp only [programRename,tripleInputsRename,sucRelabel,zRelabel] at selected
    simp only [goal,lexicalReportRename,namedRename]
    exact (exact_OpenLexicalBoundSlot R P.syntaxGuard P.annotation P.admission (annArgs F Decl) DA
      B β Δ y t k (parsed.relabel j) newStatic reports).mpr selected

#print axioms exact_LexicalBoundStaticReindex
#print axioms exact_OpenLexicalBoundLeafRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalBoundLeafProofV1
