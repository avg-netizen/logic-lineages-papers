module

import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsSelectorsProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenBindingProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenBodyProof

/-! Open frame validation for frozen target SHA-256
`57de4ad15c26f08a07ae8723287c4f8d3c137b263d64e6e30d46abcbee052622`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPreviousProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionAccept conjunctionRecover)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof
  (compositionValue outputTransport projectionValue programRename valueUnique)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalLessThanSupportProof (oneConstantValue)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalCoverHeaderFieldsSelectorsProof (selectorCases)
open NumberedWindowInternalFreshProbeParsedEmitter (addressGood rawContext rawResult rawLeast)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseAddressPositiveOpenBindingProof (addressReportRename)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (quadInputsRename)
open NumberedWindowInternalSparsePathEnvelope (exactBody)
open NumberedWindowInternalSparsePathEnvelopeOpenBodyProof (readPackedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (packedArity)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (makeUnary unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1 (exact_FrameInstanceBoundary)
open Paper16AccessibilityMilestoneStructuralStackFrameProofV2 (exact_FramePushZero exact_FramePushPositive exact_StackFrameReads)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1
  (frameOn framePush frameSource frameTerm previousSource suppliedContext)
open Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1

attribute [local irreducible] programGraph

abbrev D (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (f : Formula α) :=
  Nonempty (Derivation B Γ f)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

open Paper16AccessibilityMilestoneStructuralStackValidatedPushPrimitiveProofV1 (wire)

theorem previousCases (ty u e s : OTerm α) (goal : Formula α)
    (held : G B Γ previousFrameCheck (suc z) ![ty,u,e,s])
    (zero : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (eqn (e.relabel j) z) →
      D B Δ (goal.relabel j))
    (positive : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (src dst bare : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) → D B Δ (eqn (e.relabel j) (frameTerm src dst bare)) →
      D B Δ (goal.relabel j)) :
    D B Γ goal := by
  apply optionGraphCases (.projection 0) ![e] goal
  · intro β j Δ retain found
    rw [unaryInputsRename] at found
    exact zero β j Δ retain (valueUnique (.projection 0) (e.relabel j) z ![e.relabel j]
      (projectionValue 0 (![e.relabel j] : Fin 1 → OTerm β)) found)
  · intro β j Δ prior retain found
    rw [unaryInputsRename] at found
    let v := e.relabel j
    let xs : Fin 4 → OTerm β := ![ty.relabel j,u.relabel j,v,s.relabel j]
    have same := valueUnique (.projection 0) v (suc prior) ![v] (projectionValue 0 (![v] : Fin 1 → OTerm β)) found
    have check := renameInto held j Δ retain
    simp only [programRename,quadInputsRename,sucRelabel,zRelabel] at check
    have present := outputTransport (.projection 2) v (suc prior) xs same (projectionValue 2 xs)
    have accepted := successorBranchElim (.projection 2) (constantOne 4) (frameOn (exactBody 3) 2)
      (suc z) prior xs present check
    have arity := (wire (exactBody 3) 2 (suc z) xs).mp accepted
    apply selectorCases B 3 β Δ v (.projection 0) (goal.relabel j)
    intro γ k Ξ fields keep length reports
    rcases fields with _ | ⟨src,_ | ⟨dst,_ | ⟨bare,_ | ⟨last,rest⟩⟩⟩⟩ <;> simp at length
    let v' := v.relabel k
    have test := renameInto arity k Ξ keep
    simp only [programRename,unaryInputsRename,sucRelabel,zRelabel] at test
    have here : G B Ξ (.projection 0) v' ![v'] := projectionValue 0 ![v']
    have read := readPackedBody B 3 γ Ξ v' (.projection 0) [src,dst,bare] rfl
      (makeUnary (exactBody 3) (.projection 0) (suc z) v' v' test here) reports
    have shape : D B Ξ (eqn (e.relabel (k ∘ j)) (frameTerm src dst bare)) := by
      simpa only [v',v,Term.relabel_relabel] using
        valueUnique (.projection 0) v' (frameTerm src dst bare) ![v'] here read
    have both (f : Formula α) (hf : f ∈ Γ) : f.relabel (k ∘ j) ∈ Ξ := by
      rw [← formulaRelabelComposition j k f]
      exact keep _ (retain f hf)
    rw [formulaRelabelComposition j k goal]
    exact positive γ (k ∘ j) Ξ src dst bare both shape


#print axioms previousCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackValidatedPushPreviousProofV1
