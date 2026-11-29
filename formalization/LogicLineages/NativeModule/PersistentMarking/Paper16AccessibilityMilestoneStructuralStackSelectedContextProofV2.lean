module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedContextTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Actual joined window context reports. Frozen target SHA-256
`6b797d22c84cb7ac7ad1217742f741bf823b77de80d78c0d3dbc550186382d31`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedContextProofV2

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
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralCoveredMemo (contextPresent ownSeed)
open NumberedWindowInternalLiteralCoveredMemoRowSupportProof (coverageReport)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePackedLeast (contextOption)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (joinedWindowHalves)
open Paper16AccessibilityMilestoneStructuralStackContextParserProofV1 (exact_ParsedContextPush)
open Paper16AccessibilityMilestoneStructuralStackSelectedContextTargetsV2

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

theorem exact_SelectedWindowContext : SelectedWindowContext := by
  intro s base T V TV M B α Γ ctx ty raw goal Q window next
  have cover := (joinedWindowHalves s base T V TV M ctx ty raw window).2.1
  exact parserFromCover _ s ctx raw goal cover next

theorem exact_SelectedWindowContextExtension : SelectedWindowContextExtension := by
  intro s base T V TV M B α Γ ctx ty raw binder goal Q window next
  apply exact_SelectedWindowContext s base T V TV M B α Γ ctx ty raw goal window
  intro β j Δ parsed keep initial
  apply exact_ParsedContextPush B β Δ (binder.relabel j) (ctx.relabel j) parsed (goal.relabel j) initial
  intro γ k Ξ extended stay pushed
  let m := k ∘ j
  have both (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ Ξ := by
    rw [← formulaRelabelComposition j k f]
    exact stay _ (keep f hf)
  have old := renameInto initial k Ξ stay
  simp only [unaryRename,sucRelabel,Term.relabel_relabel] at old
  have updated : D B Ξ (unary parser (suc extended)
      (rawCons (binder.relabel m) (ctx.relabel m))) := by
    simpa only [m,Term.relabel_relabel,NumberedWindowInternalSparseFieldParserTargets.parserGraph,unary] using pushed
  rw [formulaRelabelComposition j k goal]
  exact next γ m Ξ (parsed.relabel k) extended both old updated

#print axioms exact_SelectedWindowContext
#print axioms exact_SelectedWindowContextExtension

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedContextProofV2
