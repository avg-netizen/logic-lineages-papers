module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinPositiveProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaBodyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalApplicationStepPeelSupportProof (andLeft andRight)
open ID1Completion.InternalApplicationCertificateConstructorsSyntaxProof (graph2Rename)
open ID1Completion.InternalControlGraphSupportProof (programRename outputTransport)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementsHold)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinReportProofV1 (exact_OpenLexicalJoinHolds)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalJoinPositiveProofV1 (exact_OpenLexicalJoinPositive)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalTypedLambdaBodyProofV1 (exact_LexicalStaticTermRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicIntroProofV1 (exact_OpenLexicalIntrinsicIntro)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenLexicalUnaryPairCases : OpenLexicalUnaryPairCases := by
  intro P Q B α Γ rawLeft rawRight goal use
  apply programCases P ![rawLeft] goal
  intro β j Δ left keep a
  simp only [inputsRename] at a
  apply programCases Q ![rawRight.relabel j] (goal.relabel j)
  intro γ k Ξ right keep' b
  simp only [inputsRename,Term.relabel_relabel] at b
  have leftReport := renameInto a k Ξ keep'
  simp only [programRename,inputsRename,Term.relabel_relabel] at leftReport
  have retain : ∀ f ∈ Γ, f.relabel (k ∘ j) ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ keep' (f.relabel j) (keep f mem)
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Ξ (left.relabel k) right retain leftReport b

set_option maxHeartbeats 570000 in
theorem exact_OpenLexicalTypedJoinedSource : OpenLexicalTypedJoinedSource := by
  intro P Q B α Γ ctx rawLeft rawRight tyLeft tyRight parsed joined goal lStatic rStatic parse holds read use
  apply exact_OpenLexicalUnaryPairCases P.requirements Q.requirements B α Γ rawLeft rawRight goal
  intro β j Δ left right keep leftRun rightRun
  have pair := read β j Δ left right keep leftRun rightRun
  apply exact_OpenLexicalJoinPositive B β Δ left right (joined.relabel j) (goal.relabel j) pair
  intro γ k Ξ a b keep' ea eb emitted
  let m := k ∘ j
  let x := rawLeft.relabel m
  let y := rawRight.relabel m
  let t := tyLeft.relabel m
  let u := tyRight.relabel m
  let c := ctx.relabel m
  have retain : ∀ f ∈ Γ, f.relabel m ∈ Ξ := by
    intro f mem
    exact (formulaRelabelComposition j k f) ▸ keep' (f.relabel j) (keep f mem)
  have foundLeft := renameInto leftRun k Ξ keep'
  have foundRight := renameInto rightRun k Ξ keep'
  simp only [unaryRename,Term.relabel_relabel] at foundLeft foundRight
  have reqLeft := outputTransport P.requirements (left.relabel k) (suc a) ![x] ea foundLeft
  have reqRight := outputTransport Q.requirements (right.relabel k) (suc b) ![y] eb foundRight
  have slot := renameInto holds m Ξ retain
  simp only [requirementsHold,graph2Rename,sucRelabel,zRelabel] at slot
  have joinedReq := (exact_OpenLexicalJoinHolds B γ Ξ a b (joined.relabel m) c
    (by simpa only [m,Term.relabel_relabel] using emitted)).mp slot
  have parsedCtx := renameInto parse m Ξ retain
  simp only [parserRename,sucRelabel] at parsedCtx
  obtain ⟨validL,acceptedL,typeL⟩ := exact_LexicalStaticTermRename P.syntaxGuard P.annotation P.admission
    rawLeft tyLeft m retain lStatic
  obtain ⟨validR,acceptedR,typeR⟩ := exact_LexicalStaticTermRename Q.syntaxGuard Q.annotation Q.admission
    rawRight tyRight m retain rStatic
  have typedL := exact_OpenLexicalIntrinsicIntro B γ Ξ P.syntaxGuard P.annotation P.admission P.requirements
    c x t (parsed.relabel m) a ⟨validL,acceptedL,typeL,reqLeft,parsedCtx,andLeft joinedReq⟩
  have typedR := exact_OpenLexicalIntrinsicIntro B γ Ξ Q.syntaxGuard Q.annotation Q.admission Q.requirements
    c y u (parsed.relabel m) b ⟨validR,acceptedR,typeR,reqRight,parsedCtx,andRight joinedReq⟩
  rw [formulaRelabelComposition]
  exact use γ m Ξ retain typedL typedR

#print axioms exact_OpenLexicalUnaryPairCases
#print axioms exact_OpenLexicalTypedJoinedSource

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalPairSourceProofV1
