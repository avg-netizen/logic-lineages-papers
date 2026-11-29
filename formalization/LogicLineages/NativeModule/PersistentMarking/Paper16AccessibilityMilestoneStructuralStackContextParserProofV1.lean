module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenConsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenConsBuildProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Open parser push and pop at frozen SHA-256
`426f16b6e18abef3410a69ff88270048367b5d70b0c9b03ba21f3f72e5166748`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceBranchProof (successorBranchIntro)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue projectionValue successorValue valueUnique outputTransport zeroSuccessorCases)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParser (parser prependPayload prependResult)
open NumberedWindowInternalSparseFieldParserOpenConsBuildProof (consFromPrepend)
open NumberedWindowInternalSparseFieldParserOpenConsProof (rejectedTail)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (parserRename binaryInputsRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePairGraphProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename rawConsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackContextParserTargetsV1
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)

attribute [local irreducible] programGraph

theorem exact_ParsedContextTail : ParsedContextTail := by
  intro B α Γ binder context present goal parserAtCons use
  apply programCases parser ![context] goal
  intro β j Δ value keep raw
  rw [inputsRename] at raw
  have outer := renameInto parserAtCons j Δ keep
  simp only [parserRename, rawConsRename, sucRelabel] at outer
  apply zeroSuccessorCases Δ value (goal.relabel j)
  · let empty := eqn value z
    have zero : Nonempty (Derivation B (empty :: Δ) empty) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    have inner := outputTransport parser value z ![context.relabel j] zero (addOne empty raw)
    let cell := rawCons (binder.relabel j) (context.relabel j)
    obtain ⟨record⟩ := consGraph (body := B) (Γ := empty :: Δ) (binder.relabel j) (context.relabel j)
    obtain ⟨inner⟩ := inner
    have blocked := closedApply (rejectedTail B β cell (binder.relabel j) (context.relabel j))
      ⟨Derivation.conjunctionIntroduction record inner⟩
    exact (valueUnique parser (suc (present.relabel j)) z ![cell] (addOne empty outer) blocked).map
      (fun eq => Derivation.explosion (sucNeZeroApply eq))
  · intro γ k Ω count keep' eq
    have captured := renameInto raw k Ω keep'
    change Nonempty (Derivation B Ω ((parserGraph value (context.relabel j)).relabel k)) at captured
    rw [parserRename,Term.relabel_relabel] at captured
    let m := k ∘ j
    have positive := outputTransport parser (value.relabel k) (suc count) ![context.relabel m] eq captured
    have retain : ∀ φ ∈ Γ, φ.relabel m ∈ Ω := by
      intro φ mem
      simpa only [m,formulaRelabelComposition] using keep' _ (keep φ mem)
    rw [formulaRelabelComposition]
    exact use γ m Ω count retain positive

theorem exact_ParsedContextPush : ParsedContextPush := by
  intro B α Γ binder context present goal tail use
  let pred : Program 2 := .composition predecessor (fun _ : Fin 1 => .projection 1)
  let payload : Program 2 := .composition consCode ![.projection 0,pred]
  apply programCases payload ![binder,suc present] goal
  intro β j Δ code keep run
  simp only [binaryInputsRename,sucRelabel] at run
  have valid := renameInto tail j Δ keep
  simp only [parserRename,sucRelabel] at valid
  let b := binder.relabel j
  let c := context.relabel j
  let q := present.relabel j
  let tape : Fin 2 → OTerm β := ![b,suc q]
  have successor : G B Δ prependPayload (suc code) tape := by
    apply compositionValue .succ (fun _ : Fin 1 => payload) (suc code)
      tape ![code] (successorValue ![code])
    intro i
    obtain rfl := Fin.eq_zero i
    exact run
  have prepend : G B Δ prependResult (suc code) tape :=
    successorBranchIntro (.projection 1) (constantZero 2) prependPayload (suc code) q tape
      (projectionValue 1 tape) successor
  have parsed := consFromPrepend (suc code) (rawCons b c) b c (suc q) (consGraph b c) valid prepend
  exact use β j Δ code keep parsed

#print axioms exact_ParsedContextTail
#print axioms exact_ParsedContextPush

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserProofV1
