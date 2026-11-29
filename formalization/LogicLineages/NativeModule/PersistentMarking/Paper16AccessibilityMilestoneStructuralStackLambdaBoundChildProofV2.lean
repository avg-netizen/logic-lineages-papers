module

import LogicLineages.PersistentMarking.NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundChildTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundWindowProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesOpenDataProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralOpenMatchedReportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Same installed window for a bound lambda child. Frozen target SHA-256
`46602cbc7b4c2fc254a933b96061236d2a13912e635b433530a80f9850e2c883`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundChildProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (compositionValue programRename projectionValue valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalCoverNamedLeafMeasureTargets (namedMeasureBase)
open NumberedWindowInternalCoverNamedLeavesOpenDataProof (namedRename)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalCoverSelectedGrammarLambdaOwnTermPartProof (lambdaRename)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets (lambdaLexicalBase)
open NumberedWindowInternalFactoredAuxOwnCoverTargets (typesTerm)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralCoveredMemo (contextPresent ownSeed)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalLiteralFiniteScalarGuardProof (finiteCodes)
open NumberedWindowInternalLiteralOpenMatchedReportProof (membershipRename)
open NumberedWindowInternalLiteralTypeMembershipTargets (literalMembership)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePackedLeast (contextOption)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalOpenProofV1 (exact_LexicalResultLambdaChild)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaLexicalTargetsV2 (lexicalResultBase)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (joinedWindowHalves)
open Paper16AccessibilityMilestoneLambdaClipWindowTargetsV2 (lambdaClipWindow)
open Paper16AccessibilityMilestoneStructuralStackBoundSyntaxProofV1 (exact_InstalledBoundSyntax)
open Paper16AccessibilityMilestoneStructuralStackBoundWindowProofV1 (exact_BoundWindowInContext)
open Paper16AccessibilityMilestoneStructuralStackContextParserProofV1 (exact_ParsedContextPush)
open Paper16AccessibilityMilestoneStructuralStackLambdaBoundChildTargetsV2
open Paper16AccessibilityMilestoneStructuralStackLexicalProofV1 (exact_LexicalSlotNewest)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (atomTypeFront)

attribute [local irreducible] programGraph

private abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem parserFromCover (C : Program 3) (s : Settings) (ctx raw : OTerm α) (goal : Formula α)
    (cover : D B Γ (coverageReport C s ctx raw))
    (next : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (parsed : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      D B Δ (unary parser (suc parsed) (ctx.relabel j)) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply optionGraphCases parser ![ctx] goal
  · intro β j Δ keep zero
    rw [unaryInputsRename] at zero
    let tape : Fin 3 → OTerm β := ![ctx.relabel j,z,raw.relabel j]
    have ctxOK := renameInto cover j Δ keep
    simp only [coverageReport,programRename,tripleInputsRename,sucRelabel,zRelabel] at ctxOK
    obtain ⟨both⟩ := conjunctionRecover contextPresent (ownSeed C s) tape ctxOK
    have old : D B Δ (programGraph contextOption z tape) := by
      apply compositionValue parser (fun _ : Fin 1 => .projection 0) z tape ![ctx.relabel j] zero
      intro i
      obtain rfl := Fin.eq_zero i
      exact projectionValue 0 tape
    have no := zeroBranchElim contextOption (constantZero 3) (constantOne 3) (suc z) tape
      old ⟨Derivation.conjunctionLeft both⟩
    obtain ⟨none⟩ := valueUnique (constantZero 3) (suc z) z tape no (constantZeroValue tape)
    exact ⟨Derivation.explosion (sucNeZeroApply none)⟩
  · intro β j Δ parsed keep yes
    rw [unaryInputsRename] at yes
    exact next β j Δ parsed keep yes

theorem exact_BoundLambdaChildAtSelectedWindow : BoundLambdaChildAtSelectedWindow := by
  intro s seed T TV V₀ M B α Γ ctx bind typ i result V Q raw pushed member typed typeShape slot parent
  let base := lexicalResultBase s seed T
  let baseM := namedMeasureBase M
  let inner := lambdaClipWindow (atomTypeFront (lambdaLexicalBase s seed T))
  let goal := windowAt Q pushed typ raw
  have cover := (joinedWindowHalves s base T V TV baseM ctx result (lambdaTerm bind raw) parent).2.1
  apply parserFromCover _ s ctx (lambdaTerm bind raw) goal cover
  intro β j Δ parsed keep reports
  apply exact_ParsedContextPush B β Δ (bind.relabel j) (ctx.relabel j) parsed (goal.relabel j) reports
  intro γ k Ξ after stay push
  let m := k ∘ j
  have both (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ξ := by
    rw [← formulaRelabelComposition j k f]
    exact stay _ (keep f hf)
  have admitted := renameInto member m Ξ both
  rw [membershipRename] at admitted
  have actual := renameInto typed m Ξ both
  simp only [unaryRename,sucRelabel,zRelabel] at actual
  have shape := renameInto typeShape m Ξ both
  simp only [unaryRename,sucRelabel,zRelabel] at shape
  have selected := renameInto slot m Ξ both
  simp only [programRename,tripleInputsRename,sucRelabel,zRelabel,pushed,rawConsRename] at selected
  have syntaxReport := exact_InstalledBoundSyntax TV V₀ B γ Ξ (typ.relabel m) (i.relabel m) shape
  have parserReport : D B Ξ (unary parser (suc after) (rawCons (bind.relabel m) (ctx.relabel m))) := by
    simpa only [m,Term.relabel_relabel,NumberedWindowInternalSparseFieldParserTargets.parserGraph,unary] using push
  have made := exact_BoundWindowInContext s inner T V TV M B γ Ξ
    (rawCons (bind.relabel m) (ctx.relabel m)) (typ.relabel m) (i.relabel m) after
    admitted actual parserReport selected syntaxReport
  rw [formulaRelabelComposition j k goal]
  simp only [goal,windowRename,pushed,rawConsRename,raw,namedRename]
  exact made.1

theorem exact_BoundZeroLambdaChildAtSelectedWindow : BoundZeroLambdaChildAtSelectedWindow := by
  intro s seed T TV V₀ M W codes guards B α Γ ctx bind result V Q raw parent
  let goal := windowAt Q (rawCons bind ctx) bind raw
  apply exact_LexicalResultLambdaChild s seed T V TV (namedMeasureBase M) B α Γ
    ctx bind raw result goal parent
  intro β j Δ cod keep earlier
  let c := ctx.relabel j
  let d := bind.relabel j
  have membership : D B Δ (literalMembership s.types d) := earlier.domain
  have inWindow : D B Δ (literalMembership (finiteCodes W) d) := by rw [← codes]; exact membership
  obtain ⟨admitted,syntaxReport⟩ := guards B β Δ d inWindow
  have zero := (exact_LexicalSlotNewest B β Δ d c d).mpr ⟨refl d⟩
  have old := renameInto parent j Δ keep
  simp only [windowRename,lambdaRename,raw,namedRename,zRelabel] at old
  have accepted := exact_BoundLambdaChildAtSelectedWindow s seed T TV V₀ M B β Δ
    c d d z (result.relabel j) membership admitted syntaxReport zero old
  simp only [goal,windowRename,rawConsRename,raw,namedRename,zRelabel]
  exact accepted

#print axioms exact_BoundLambdaChildAtSelectedWindow
#print axioms exact_BoundZeroLambdaChildAtSelectedWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLambdaBoundChildProofV2
