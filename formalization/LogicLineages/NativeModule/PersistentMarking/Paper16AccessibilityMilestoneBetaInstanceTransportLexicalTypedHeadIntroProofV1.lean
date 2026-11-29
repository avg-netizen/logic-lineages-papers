module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalOrdinaryRowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalNumberedRowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationStepPeelSupportProof (andIntro)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTargets (ordinaryKey)
open NumberedWindowInternalCoverSelectedGrammarOrdinaryOwnTermPartProof (ordinaryRename)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationHeadTerms)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardOrdinary exact_GuardNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1 (exact_OpenLexicalIntrinsicIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinProofV1 (exact_OpenLexicalTypedJoin)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalOrdinaryRowProofV1 (exact_OpenLexicalOrdinaryRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalNumberedRowProofV1 (exact_OpenLexicalNumberedRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_LexicalHeadReportsRename {β : Type} (s : Settings) (HV : Program 1)
    (head : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (reports : LexicalHeadReports s HV B Γ head) :
    LexicalHeadReports s HV B Δ (head.relabel j) := by
  have one := renameInto reports.1 j Δ keep
  have two := renameInto reports.2 j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at one two
  exact ⟨one,two⟩

theorem exact_LexicalNumberedTypeReportsRename {β : Type} (s : Settings) (TV : Program 1)
    (ty : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (reports : LexicalNumberedTypeReports s TV B Γ ty) :
    LexicalNumberedTypeReports s TV B Δ (ty.relabel j) := by
  have one := renameInto reports.1 j Δ keep
  have two := renameInto reports.2 j Δ keep
  simp only [unaryRename,sucRelabel,zRelabel] at one two
  exact ⟨one,two⟩

set_option maxHeartbeats 700000 in
theorem exact_OpenLexicalTypedOrdinaryIntro : OpenLexicalTypedOrdinaryIntro := by
  intro s F Decl DA R TV HV B α Γ ctx head args ty fieldTypes P A allowed decl declArgs source
  let Ann := annType F Decl
  let Args := annArgs F Decl
  let T := literalMember s.window.1
  let H := literalMember s.window.2
  apply exact_OpenLexicalIntrinsicCases B α Γ A.syntaxGuard A.annotation A.admission A.requirements
    ctx args fieldTypes (lexicalReport P ctx (ordinaryKey head args) ty) source
  intro β j Δ parsed need keep data
  let h := head.relabel j
  let a := args.relabel j
  let t := ty.relabel j
  let l := fieldTypes.relabel j
  let c := ctx.relabel j
  have retained := exact_LexicalHeadReportsRename s HV head j Δ keep allowed
  have ownType := renameInto decl j Δ keep
  have wanted := renameInto declArgs j Δ keep
  simp only [unaryRename] at ownType wanted
  have valid := (exact_GuardOrdinary Ann TV HV (constantOne 1) B β Δ h a).mpr
    (andIntro retained.1 data.1)
  have live := (exact_GuardOrdinary Ann (conjunction TV T) (conjunction HV H) T B β Δ h a).mpr
    (andIntro retained.2 data.2.1)
  have knownType := (exact_AnnotationHeadTerms F Decl B β Δ h t l a a).1 ownType
  have needed := (exact_OpenLexicalOrdinaryRequirements R Ann Args DA B β Δ h a l l need
    data.2.2.1 wanted).mpr (andIntro ⟨refl l⟩ data.2.2.2.1)
  simp only [lexicalReportRename,ordinaryRename]
  exact exact_OpenLexicalIntrinsicIntro B β Δ P.syntaxGuard P.annotation P.admission P.requirements
    c (ordinaryKey h a) t parsed need ⟨valid,live,knownType,needed,data.2.2.2.2.1,data.2.2.2.2.2⟩

set_option maxHeartbeats 730000 in
theorem exact_OpenLexicalTypedNumberedIntro : OpenLexicalTypedNumberedIntro := by
  intro s F Decl DA R TV HV B α Γ ctx head ty mark base extras fieldTypes extraTypes P A allowed admittedTy declared
    first last
  let Ann := annType F Decl
  let Args := annArgs F Decl
  let T := literalMember s.window.1
  let H := literalMember s.window.2
  apply exact_OpenLexicalTypedJoin A A P B α Γ ctx base fieldTypes extras extraTypes _ ty first last
  intro β j Δ _ _ baseNeed extraNeed total keep baseRows extraRows joined
  let h := head.relabel j
  let t := ty.relabel j
  let m := mark.relabel j
  let a := base.relabel j
  let b := extras.relabel j
  let l := fieldTypes.relabel j
  have retained := exact_LexicalHeadReportsRename s HV head j Δ keep allowed
  have ht := exact_LexicalNumberedTypeReportsRename s TV ty j Δ keep admittedTy
  have wanted := renameInto declared j Δ keep
  simp only [unaryRename] at wanted
  have valid := (exact_GuardNumbered Ann TV HV (constantOne 1) B β Δ h t m a b).mpr
    (andIntro retained.1 (andIntro ht.1 (andIntro baseRows.1 extraRows.1)))
  have live := (exact_GuardNumbered Ann (conjunction TV T) (conjunction HV H) T B β Δ h t m a b).mpr
    (andIntro retained.2 (andIntro ht.2 (andIntro baseRows.2.1 extraRows.2.1)))
  have knownType := (exact_AnnotationHeadTerms F Decl B β Δ h t m a b).2
  have needed := (exact_OpenLexicalNumberedRequirements R Ann Args DA B β Δ h t m a b
    l l baseNeed extraNeed total baseRows.2.2.1 wanted baseRows.2.2.2.1 extraRows.2.2.2.1).mpr
    (andIntro ⟨refl l⟩ joined)
  simp only [numberedRename]
  exact ⟨⟨valid,live,knownType⟩,needed⟩

#print axioms exact_LexicalHeadReportsRename
#print axioms exact_LexicalNumberedTypeReportsRename
#print axioms exact_OpenLexicalTypedOrdinaryIntro
#print axioms exact_OpenLexicalTypedNumberedIntro

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1
