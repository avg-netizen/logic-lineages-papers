module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalFreshProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictSealedWindowProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (z rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralSingletonLambdaAcceptedChildProof (rawLambdaTermRename)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictArrowRetape)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictWindowTypeMove)
open Paper16AccessibilityMilestoneStructuralStackCoherentErasureProofV1 (exact_CoherentWindowErasure)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroShiftTargetsV1 (zeroShiftSyntax)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalSingletonPolicyProofV1 (exact_LexicalInstanceHeaders)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedJoinTargetsV1 (lexicalReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalLambdaSourceProofV1
  (exact_OpenLexicalLambdaSource exact_OpenLexicalTypeTransport)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixLambdaProofV1 (lexicalReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalMatrixTypedRetapeProofV1 (exact_OpenLexicalResultRetape)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFreshProofV2 (exact_AlignLambdaTypes)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalFormerProofV1 (exact_OpenLexicalFormerReplayRows)
open Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshTargetsV3

attribute [local irreducible] programGraph

private theorem renameBinder {α : Type} {B : Positive (Fin 1)} {Γ : List (Formula α)}
    (fn bind dom body : OTerm α)
    (shape : D B Γ (eqn fn (rawLambdaTerm bind body))) (same : D B Γ (eqn bind dom)) :
    D B Γ (eqn fn (rawLambdaTerm dom body)) := by
  let rest := rawCons body z
  let tag : OTerm α := numeral 2
  have fields := exact_OpenStrictArrowRetape bind rest dom rest same ⟨refl rest⟩
  obtain ⟨converted⟩ := exact_OpenStrictArrowRetape tag (rawCons bind rest) tag (rawCons dom rest)
    ⟨refl tag⟩ fields
  obtain ⟨old⟩ := shape
  exact ⟨trans old converted⟩

set_option maxHeartbeats 850000 in
theorem exact_OpenLexicalCoherentFresh : OpenLexicalCoherentFresh := by
  intro replay singleton s inside F Decl DA R TV HV M P rows
  intro B α Γ u ctx result dom cod fn arg bind body goal _ _ parsed lambda fnWin argWin finish
  let Q := lexicalFreshWindow s F Decl DA R TV HV M
  let old := lexicalFormer s F Decl DA R TV HV
  let V := zeroShiftSyntax P.syntaxGuard TV
  have headers := exact_LexicalInstanceHeaders F Decl TV HV
  have fnTyped : D B Γ (lexicalReport P ctx fn result) :=
    exact_CoherentWindowErasure s F Decl DA R HV V TV M old headers B α Γ ctx result fn fnWin
  have argTyped : D B Γ (lexicalReport P ctx arg dom) :=
    exact_CoherentWindowErasure s F Decl DA R HV V TV M old headers B α Γ ctx dom arg argWin
  have literal : D B Γ (lexicalReport P ctx (lambdaTerm bind body) result) :=
    exact_OpenLexicalResultRetape P B α Γ ctx fn (lambdaTerm bind body) result lambda fnTyped
  apply exact_OpenLexicalLambdaSource s F Decl DA R TV HV B α Γ ctx bind body result goal literal
  intro β j Δ childTy keep arrow _ child
  let x := ctx.relabel j
  let b := bind.relabel j
  let d := dom.relabel j
  let c := cod.relabel j
  let a := arg.relabel j
  let r := body.relabel j
  have given := renameInto parsed j Δ keep
  have input := renameInto argTyped j Δ keep
  have fnShape := renameInto lambda j Δ keep
  simp only [eqnRelabel,rawConsRename] at given
  simp only [lexicalReportRename] at input
  simp only [eqnRelabel,rawLambdaTermRename] at fnShape
  obtain ⟨domain,codomain⟩ := exact_AlignLambdaTypes B β Δ (result.relabel j) b childTy d c arrow given
  have actualArg : D B Δ (lexicalReport P x a b) :=
    exact_OpenLexicalTypeTransport P B β Δ x a d b (domain.map symm) input
  have corrected := renameBinder (fn.relabel j) b d r fnShape domain
  apply singleton s F Decl DA R TV HV B β Δ x b a r childTy (goal.relabel j) actualArg child
  intro γ k Ξ image retain observed obtained
  let m := k ∘ j
  have preserve : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ retain (f.relabel j) (keep f mem)
  have same := renameInto codomain k Ξ retain
  have shape := renameInto corrected k Ξ retain
  simp only [eqnRelabel] at same
  simp only [eqnRelabel,rawLambdaTermRename] at shape
  have admitted : D B Ξ (windowAt Q (x.relabel k) (childTy.relabel k) image) :=
    replay s inside F Decl DA R TV HV M old rows B γ Ξ (x.relabel k) (childTy.relabel k) image obtained
  have destination := strictWindowTypeMove Q (x.relabel k) (childTy.relabel k) (c.relabel k) image same admitted
  rw [formulaRelabelComposition]
  exact finish γ m Ξ image preserve
    (by simpa only [m,d,r,Term.relabel_relabel] using shape)
    (by simpa only [m,a,r,Term.relabel_relabel] using observed)
    (by simpa only [m,x,c,Term.relabel_relabel] using destination)

theorem exact_OpenLexicalCoherentFreshWithCover : OpenLexicalCoherentFreshWithCover := by
  intro replay singleton s inside F Decl DA R TV HV M decl covers
  exact exact_OpenLexicalCoherentFresh replay singleton s inside F Decl DA R TV HV M
    (exact_OpenLexicalFormerReplayRows s inside F Decl DA R TV HV M decl covers)

#print axioms exact_OpenLexicalCoherentFresh
#print axioms exact_OpenLexicalCoherentFreshWithCover

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLexicalCoherentFreshProofV1
