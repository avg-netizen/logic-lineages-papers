module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameStepProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof

/-! Recover the actual admitted tail from one native list cons.
Frozen target SHA-256 `c6d924e3dc6a6794bc98e74e78c0ce0b563314ffb3c5053e00eb3f9487bd9738`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalRawListRecursion (recGraph)
open ID1Completion.InternalRawListRecursionProof (consForward stepCases)
open ID1Completion.InternalControlGraphSupportProof (outputTransport programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc sucRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (typedFrameFold typedFrameStep)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameStepProofV1 (exact_TypedFrameStepPreviousCases)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesTargetsV1

attribute [local irreducible] programGraph

theorem exact_TypedFrameFoldConsCases : TypedFrameFoldConsCases := by
  intro scalar B α Γ ty arg code tail src dst goal cons checked use
  let entry := rawCons ty arg
  let ps : Fin 1 → OTerm α := ![dst]
  let step := typedFrameStep scalar
  have called : Nonempty (Derivation B Γ (recGraph .succ step (suc src) code ps)) := checked
  have folded := consForward .succ step code entry tail (suc src) ps cons called
  apply stepCases .succ step (suc src) entry tail ps goal folded
  intro β j Δ result keep earlier head
  have inputs : (fun i => (ps i).relabel j) = (![dst.relabel j] : Fin 1 → OTerm β) := by
    funext i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [inputs] at earlier head
  simp only [entry,rawConsRename,sucRelabel] at head
  have earlier' : G B Δ (typedFrameFold scalar) result ![tail.relabel j,dst.relabel j] := earlier
  apply exact_TypedFrameStepPreviousCases scalar B β Δ (ty.relabel j) (arg.relabel j) result
    (dst.relabel j) (src.relabel j) (goal.relabel j) head
  intro γ k omega prior stay same entryOK prefixed
  let m := k ∘ j
  have both (f : Formula α) (hf : f ∈ Γ) : f.relabel m ∈ omega := by
    rw [← formulaRelabelComposition j k f]
    exact stay _ (keep f hf)
  have calledBefore := renameInto earlier' k omega stay
  simp only [programRename,binaryInputsRename,Term.relabel_relabel] at calledBefore
  have old : G B omega (typedFrameFold scalar) (suc prior) ![tail.relabel m,dst.relabel m] :=
    outputTransport (typedFrameFold scalar) (result.relabel k) (suc prior)
      ![tail.relabel m,dst.relabel m] same calledBefore
  rw [formulaRelabelComposition j k goal]
  exact use γ m omega prior both old
    (by simpa only [m,Term.relabel_relabel] using entryOK)
    (by simpa only [m,Term.relabel_relabel] using prefixed)

#print axioms exact_TypedFrameFoldConsCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesProofV1

