module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadSourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalNumberedInputsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight)
open ID1Completion.InternalControlGraphSupportProof (valueUnique outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary suc)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename inputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (numberedRename)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardNumbered)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationHeadTerms)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceProofV1
  (exact_OpenLexicalUnaryPairCases exact_OpenLexicalTypedJoinedSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalNumberedInputsProofV1 (exact_OpenLexicalNumberedInputs)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
  (selectedTermRequirements selectedArgsRequirements)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadIntroProofV1
  (exact_LexicalHeadReportsRename exact_LexicalNumberedTypeReportsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadTargetsV1
  (LexicalHeadReports LexicalNumberedTypeReports)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedHeadSourceTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem threeObservations (P Q R : Program 1) (x y z : OTerm α) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a b c : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary P a (x.relabel j)) → D B Δ (unary Q b (y.relabel j)) →
      D B Δ (unary R c (z.relabel j)) → D B Δ (goal.relabel j)) : D B Γ goal := by
  apply exact_OpenLexicalUnaryPairCases P Q B α Γ x y goal
  intro β j Δ a b keep r s
  apply programCases R ![z.relabel j] (goal.relabel j)
  intro γ k Ξ c stay t
  have a' := renameInto r k Ξ stay
  have b' := renameInto s k Ξ stay
  simp only [unaryRename,Term.relabel_relabel] at a' b'
  simp only [inputsRename,Term.relabel_relabel] at t
  have retain : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (keep f mem)
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Ξ (a.relabel k) (b.relabel k) c retain a' b' t

private theorem numberedDeclFields (R Ann Args DA : Program 1)
    (head ty mark base extras actual expected need : OTerm α)
    (parent : D B Γ (unary (selectedTermRequirements R Ann Args DA) (suc need)
      (numberedTerm head ty mark base extras)))
    (pattern : D B Γ (unary Args actual base)) (declared : D B Γ (unary DA expected head)) :
    D B Γ (unary DA actual head) := by
  let Req := selectedArgsRequirements R Ann Args DA
  apply exact_OpenLexicalUnaryPairCases Req Req B α Γ base extras _
  intro β j Δ baseOut extraOut keep first last
  have req := renameInto parent j Δ keep
  have actual' := renameInto pattern j Δ keep
  have wanted := renameInto declared j Δ keep
  simp only [unaryRename,numberedRename,sucRelabel] at req
  simp only [unaryRename] at actual' wanted
  have checked := (exact_OpenLexicalNumberedInputs R Ann Args DA B β Δ (head.relabel j)
    (ty.relabel j) (mark.relabel j) (base.relabel j) (extras.relabel j) (actual.relabel j)
    (expected.relabel j) baseOut extraOut (need.relabel j) actual' wanted first last).mp req
  rw [unaryRename]
  exact outputTransport DA (expected.relabel j) (actual.relabel j) ![head.relabel j]
    ((andLeft checked).map symm) wanted

set_option maxHeartbeats 980000 in
theorem exact_OpenLexicalTypedNumberedSource : OpenLexicalTypedNumberedSource := by
  intro s F Decl DA R TV HV B α Γ ctx head ty mark base extras reported goal P A source use
  let Ann := annType F Decl
  let Args := annArgs F Decl
  let T := literalMember s.window.1
  let H := literalMember s.window.2
  apply threeObservations Args Args DA base extras head goal
  intro β j Δ baseTy extraTy expected keep first last declared
  have old := renameInto source j Δ keep
  simp only [lexicalReportRename,numberedRename] at old
  apply exact_OpenLexicalIntrinsicCases B β Δ P.syntaxGuard P.annotation P.admission P.requirements
    (ctx.relabel j) (numberedTerm (head.relabel j) (ty.relabel j) (mark.relabel j)
      (base.relabel j) (extras.relabel j)) (reported.relabel j) (goal.relabel j) old
  intro γ k Ξ parsed need stay rows
  let m := k ∘ j
  let h := head.relabel m
  let t := ty.relabel m
  let n := mark.relabel m
  let a := base.relabel m
  let b := extras.relabel m
  let c := ctx.relabel m
  let btBase := baseTy.relabel k
  let bt := extraTy.relabel k
  let et := expected.relabel k
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (keep f mem)
  have baseAnn := renameInto first k Ξ stay
  have extraAnn := renameInto last k Ξ stay
  have expectedFields := renameInto declared k Ξ stay
  simp only [unaryRename,Term.relabel_relabel] at baseAnn extraAnn expectedFields
  have raw := rows.1
  have admittedRaw := rows.2.1
  have annotation := rows.2.2.1
  have req := rows.2.2.2.1
  have parse := rows.2.2.2.2.1
  have slots := rows.2.2.2.2.2
  simp only [numberedRename,Term.relabel_relabel] at raw admittedRaw annotation req
  simp only [Term.relabel_relabel] at parse slots
  have tyEq := valueUnique Ann (reported.relabel m) t ![numberedTerm h t n a b] annotation
    (exact_AnnotationHeadTerms F Decl B γ Ξ h t n a b).2
  have valid := (exact_GuardNumbered Ann TV HV (constantOne 1) B γ Ξ h t n a b).mp raw
  have live := (exact_GuardNumbered Ann (conjunction TV T) (conjunction HV H) T B γ Ξ h t n a b).mp admittedRaw
  have baseFields := numberedDeclFields R Ann Args DA h t n a b btBase et need req baseAnn expectedFields
  have headFacts : LexicalHeadReports s HV B Ξ h := ⟨andLeft valid,andLeft live⟩
  have typeFacts : LexicalNumberedTypeReports s TV B Ξ t :=
    ⟨andLeft (andRight valid),andLeft (andRight live)⟩
  rw [formulaRelabelComposition]
  apply exact_OpenLexicalTypedJoinedSource A A B γ Ξ c a b btBase bt parsed need (goal.relabel m)
    ⟨andLeft (andRight (andRight valid)),andLeft (andRight (andRight live)),baseAnn⟩
    ⟨andRight (andRight (andRight valid)),andRight (andRight (andRight live)),extraAnn⟩ parse slots
  · intro δ l Ω leftOut rightOut keep' leftSeen rightSeen
    have parent := renameInto req l Ω keep'
    have fields := renameInto baseAnn l Ω keep'
    have expected := renameInto baseFields l Ω keep'
    simp only [unaryRename,sucRelabel,numberedRename] at parent
    simp only [unaryRename] at fields expected
    exact andRight ((exact_OpenLexicalNumberedInputs R Ann Args DA B δ Ω
      (h.relabel l) (t.relabel l) (n.relabel l) (a.relabel l) (b.relabel l) (btBase.relabel l) (btBase.relabel l)
      leftOut rightOut (need.relabel l) fields expected leftSeen rightSeen).mp parent)
  · intro δ l Ω keep' baseTyped extraTyped
    let whole := l ∘ m
    have retains : ∀ f ∈ Γ, f.relabel whole ∈ Ω := by
      intro f mem
      exact (formulaRelabelComposition m l f) ▸ keep' (f.relabel m) (retain f mem)
    have typeEq := renameInto tyEq l Ω keep'
    have expected := renameInto baseFields l Ω keep'
    have headData := exact_LexicalHeadReportsRename s HV h l Ω keep' headFacts
    have typeData := exact_LexicalNumberedTypeReportsRename s TV t l Ω keep' typeFacts
    simp only [eqnRelabel,t,Term.relabel_relabel] at typeEq
    simp only [unaryRename,h,Term.relabel_relabel] at expected
    rw [formulaRelabelComposition]
    exact use δ whole Ω (btBase.relabel l) (bt.relabel l) retains typeEq
      (by simpa only [h,Term.relabel_relabel] using headData)
      (by simpa only [t,Term.relabel_relabel] using typeData) expected
      (by simpa only [c,a,Term.relabel_relabel] using baseTyped)
      (by simpa only [c,b,Term.relabel_relabel] using extraTyped)

#print axioms exact_OpenLexicalTypedNumberedSource

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedNumberedSourceProofV1
