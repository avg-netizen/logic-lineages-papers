module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqnRelabel sucRelabel)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackAdmissionOpenProofV1 (exact_GuardArgCons)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType annArgs)
open Paper16AccessibilityMilestoneStructuralStackAnnotationOpenProofV1 (exact_AnnotationListCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicCasesProofV1 (exact_OpenLexicalIntrinsicCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsProofV1 (exact_OpenLexicalArgsCons)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceProofV1
  (exact_OpenLexicalUnaryPairCases exact_OpenLexicalTypedJoinedSource)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceTargetsV1

attribute [local irreducible] programGraph

set_option maxHeartbeats 720000 in
theorem exact_OpenLexicalArgsConsSource : OpenLexicalArgsConsSource := by
  intro s F Decl DA R TV HV B α Γ ctx head tail ty goal P A source use
  let Ann := annType F Decl
  let Args := annArgs F Decl
  let T := literalMember s.window.1
  let H := literalMember s.window.2
  apply exact_OpenLexicalUnaryPairCases Ann Args B α Γ head tail goal
  intro β j Δ headType tailTypes keep headAnn tailAnn
  have actual := renameInto source j Δ keep
  simp only [lexicalReportRename,rawConsRename] at actual
  apply exact_OpenLexicalIntrinsicCases B β Δ A.syntaxGuard A.annotation A.admission A.requirements
    (ctx.relabel j) (rawCons (head.relabel j) (tail.relabel j)) (ty.relabel j) (goal.relabel j) actual
  intro γ k Ξ parsed need stay rows
  let m := k ∘ j
  let x := head.relabel m
  let y := tail.relabel m
  let c := ctx.relabel m
  let t := headType.relabel k
  let u := tailTypes.relabel k
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ stay (f.relabel j) (keep f mem)
  have a := renameInto headAnn k Ξ stay
  have b := renameInto tailAnn k Ξ stay
  simp only [unaryRename,Term.relabel_relabel] at a b
  have known := exact_AnnotationListCons F Decl B γ Ξ x y t u a b
  have reported := rows.2.2.1
  simp only [rawConsRename,Term.relabel_relabel] at reported
  have equal := valueUnique Args (ty.relabel m) (rawCons t u) ![rawCons x y] reported known
  have syntaxRow := rows.1
  have admissionRow := rows.2.1
  have needRow := rows.2.2.2.1
  have parsedCtx := rows.2.2.2.2.1
  have hold := rows.2.2.2.2.2
  simp only [rawConsRename,Term.relabel_relabel] at syntaxRow admissionRow needRow
  simp only [Term.relabel_relabel] at parsedCtx hold
  have valid := (exact_GuardArgCons Ann TV HV (constantOne 1) B γ Ξ x y).mp syntaxRow
  have live := (exact_GuardArgCons Ann (conjunction TV T) (conjunction HV H) T B γ Ξ x y).mp admissionRow
  rw [formulaRelabelComposition]
  apply exact_OpenLexicalTypedJoinedSource P A B γ Ξ c x y t u parsed need (goal.relabel m)
    ⟨andLeft valid,andLeft live,a⟩ ⟨andRight valid,andRight live,b⟩ parsedCtx hold
  · intro δ l Ω p q keep' observedP observedQ
    have row := renameInto needRow l Ω keep'
    simp only [unaryRename,rawConsRename,sucRelabel] at row
    exact (exact_OpenLexicalArgsCons R Ann Args DA B δ Ω (x.relabel l) (y.relabel l)
      p q (suc (need.relabel l)) observedP observedQ).mp row
  · intro δ l Ω keep' first last
    have comparison := renameInto equal l Ω keep'
    simp only [eqnRelabel,rawConsRename,Term.relabel_relabel] at comparison
    have retain' : ∀ f ∈ Γ, f.relabel (l ∘ m) ∈ Ω := by
      intro f mem
      exact (formulaRelabelComposition m l f) ▸ keep' (f.relabel m) (retain f mem)
    rw [formulaRelabelComposition]
    exact use δ (l ∘ m) Ω (t.relabel l) (u.relabel l) retain' comparison
      (by simpa only [c,x,Term.relabel_relabel] using first)
      (by simpa only [c,y,Term.relabel_relabel] using last)

#print axioms exact_OpenLexicalArgsConsSource

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalArgsConsSourceProofV1
