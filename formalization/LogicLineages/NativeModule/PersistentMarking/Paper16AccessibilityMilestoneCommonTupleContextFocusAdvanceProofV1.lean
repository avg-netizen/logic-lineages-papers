module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSkipReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTickIterationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

/-! Frozen targetb4cd201745bc9aa4a01fa94e7923ef438d5ec7fcc1b085af3c5af053b32c2071. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue outputTransport valueUnique)
open ID1Completion.InternalAcceptanceSupportProof (programCases compositionRecover)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (zeroNeSuc)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename inputsRename unaryRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalLiteralTickIterationProof (shiftEarly)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (skipOne focusedPair pairedPrefix contextFocus)
open Paper16AccessibilityMilestoneCommonTupleContextPrefixLoopProofV1 (exact_OpenContextPrefixFromLoop exact_OpenContextPrefixToLoop)
open Paper16AccessibilityMilestoneCommonTupleContextFocusZeroProofV1 (exact_OpenContextFocusAfterDeadSkip)
open Paper16AccessibilityMilestoneCommonTupleContextSkipReadProofV1 (exact_OpenContextSkipParts)
open Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceTargetsV1
attribute [local irreducible] programGraph

theorem exact_OpenContextFocusAfterSkip : OpenContextFocusAfterSkip := by
  intro B α Γ position left right leftTail rightTail out first accepted
  apply programCases pairedPrefix ![suc position,left,right] _
  intro β j Δ state keep prefixReport
  simp only [tripleInputsRename,sucRelabel] at prefixReport
  simp only [programRename,tripleInputsRename]
  let pos := position.relabel j
  let l := left.relabel j
  let r := right.relabel j
  let a := leftTail.relabel j
  let b := rightTail.relabel j
  let o := out.relabel j
  have whole := renameInto accepted j Δ keep
  simp only [programRename,tripleInputsRename,sucRelabel] at whole
  have selected : D B Δ (programGraph focusedPair o ![state]) := by
    apply compositionRecover focusedPair (fun _ : Fin 1 => pairedPrefix) o ![suc pos,l,r] ![state] whole
    intro i
    obtain rfl := Fin.eq_zero i
    exact prefixReport
  have step := renameInto first j Δ keep
  simp only [unaryRename,rawConsRename] at step
  have loop := exact_OpenContextPrefixToLoop B β Δ (suc pos) l r state prefixReport
  have earlier := shiftEarly skipOne (rawCons l r) (rawCons a b) pos state step loop
  have advanced := exact_OpenContextPrefixFromLoop B β Δ pos a b state earlier
  apply compositionValue focusedPair (fun _ : Fin 1 => pairedPrefix) o ![pos,a,b] ![state] selected
  intro i
  obtain rfl := Fin.eq_zero i
  exact advanced

theorem exact_OpenContextFocusSuccessorParts : OpenContextFocusSuccessorParts := by
  intro B α Γ position left right out goal accepted use
  let seed := rawCons left right
  apply optionGraphCases skipOne ![seed] goal
  · intro β j Δ keep zeroReport
    simp only [inputsRename,seed,rawConsRename] at zeroReport
    have stopped := exact_OpenContextFocusAfterDeadSkip B β Δ (position.relabel j) (left.relabel j) (right.relabel j) zeroReport
    have actual := renameInto accepted j Δ keep
    simp only [programRename,tripleInputsRename,sucRelabel] at actual
    obtain ⟨bad⟩ := valueUnique contextFocus z (suc (out.relabel j))
      ![suc (position.relabel j),left.relabel j,right.relabel j] stopped actual
    exact ⟨Derivation.explosion (zeroNeSuc bad)⟩
  · intro β j Δ first keep positive
    simp only [inputsRename,seed,rawConsRename] at positive
    apply exact_OpenContextSkipParts B β Δ (left.relabel j) (right.relabel j) first (goal.relabel j) positive
    intro γ k Ω head lt rt stay leftShape rightShape pairShape
    let ren := k ∘ j
    have all (f : Formula α) (mem : f ∈ Γ) : f.relabel ren ∈ Ω := by
      simpa only [ren,formulaRelabelComposition] using stay _ (keep f mem)
    have actual := renameInto accepted ren Ω all
    simp only [programRename,tripleInputsRename,sucRelabel] at actual
    have step := renameInto positive k Ω stay
    simp only [programRename,inputsRename,sucRelabel,rawConsRename,Term.relabel_relabel] at step
    have selected : D B Ω (unary skipOne (rawCons lt rt) (rawCons (left.relabel ren) (right.relabel ren))) :=
      outputTransport skipOne (suc (first.relabel k)) (rawCons lt rt)
        ![rawCons (left.relabel ren) (right.relabel ren)] pairShape step
    have lower := exact_OpenContextFocusAfterSkip B γ Ω (position.relabel ren) (left.relabel ren) (right.relabel ren)
      lt rt (suc (out.relabel ren)) selected actual
    rw [formulaRelabelComposition]
    exact use γ ren Ω head lt rt all
      (by simpa only [ren,Term.relabel_relabel] using leftShape)
      (by simpa only [ren,Term.relabel_relabel] using rightShape) lower
#print axioms exact_OpenContextFocusAfterSkip
#print axioms exact_OpenContextFocusSuccessorParts
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceProofV1
