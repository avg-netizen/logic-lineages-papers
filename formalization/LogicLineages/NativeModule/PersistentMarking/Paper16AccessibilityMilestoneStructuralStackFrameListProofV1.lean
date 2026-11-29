module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameListTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenMalformedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldExistentialProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeTargets
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseDecodeSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphChoiceProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionClosureLogicProof

/-! Real sparse list elimination at a successful frame parser.
Frozen target SHA-256 `c01b2f6c444e7dab9a2d0c2b19ebc9dcb0f126d294f6414cf5`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameListProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof
  (zeroSuccessorCases programRename equalEqn outputTransport valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition weakenClosed)
open ID1Completion.InternalControlGraphChoiceProof (excludedMiddle)
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open ID1Completion.InternalRecursionClosureLogicProof (closedApply)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm trans congSuc cancelSuc sucNeZeroApply)
open NumberedWindowInternalSparseFieldInductionTargets (someCons malformed nonzero)
open NumberedWindowInternalSparseFieldExistentialProof (someConsCases)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenMalformedProof (nil gap)
open NumberedWindowInternalSparseDecodeSyntaxProof (unaryInputsRename)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (typedFrameFold)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameProofV2 (exact_TypedFrameFoldNil)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameReadProofV1 (exact_CheckedFrameAtParse)
open Paper16AccessibilityMilestoneStructuralStackFrameListTargetsV1

attribute [local irreducible] programGraph

theorem exact_CheckedFrameNilSource : CheckedFrameNilSource := by
  intro scalar B α Γ src dst
  have parsed : G B Γ parser (suc z) ![z] := (nil B α).map (fun p => weakenClosed p Γ)
  have objective := exact_CheckedFrameAtParse scalar B α Γ src dst z z parsed
  have atNil := exact_TypedFrameFoldNil scalar B α Γ dst
  constructor
  · intro checked
    exact (valueUnique (typedFrameFold scalar) (suc src) (suc dst) ![z,dst]
      (objective.mp checked) atNil).map cancelSuc
  · intro same
    exact objective.mpr (outputTransport (typedFrameFold scalar) (suc dst) (suc src) ![z,dst]
      (same.map (fun h => congSuc (symm h))) atNil)

theorem exact_ParsedFrameListCases : ParsedFrameListCases := by
  intro B α Γ bare code goal parsed empty cons
  refine zeroSuccessorCases Γ bare goal empty ?_
  intro β j Δ predecessor keep nonempty
  let q := bare.relabel j
  let codeHere := code.relabel j
  let f := someCons q
  have emitted := renameInto parsed j Δ keep
  simp only [programRename,unaryInputsRename,sucRelabel] at emitted
  have later : Nonempty (Derivation B (f :: Δ) (goal.relabel j)) := by
    apply someConsCases q (goal.relabel j) ⟨Derivation.hypothesis List.mem_cons_self⟩
    intro γ k omega head tail stay cell
    let m := k ∘ j
    have both (p : Formula α) (hp : p ∈ Γ) : p.relabel m ∈ omega := by
      rw [← formulaRelabelComposition j k p]
      exact stay _ (List.mem_cons_of_mem _ (keep p hp))
    have shell := consEquation (q.relabel k) head tail cell
    have returned := cons γ m omega head tail both
      (by simpa only [m,q,Term.relabel_relabel,rawCons] using shell)
    simpa only [m,formulaRelabelComposition] using returned
  have invalid : Derivation B (f.not :: Δ) (goal.relabel j) := by
    have nz : Derivation B (f.not :: Δ) (nonzero q) := by
      rw [nonzero,equalEqn]
      apply Derivation.implicationIntroduction
      let same := Classical.choice nonempty
      exact sucNeZeroApply (trans
        (symm (addHyp (addHyp same f.not) (eqn q z)))
        (Derivation.hypothesis List.mem_cons_self))
    have malformedCode : Derivation B (f.not :: Δ) (malformed q) :=
      .conjunctionIntroduction nz (.hypothesis List.mem_cons_self)
    have blocked := closedApply (gap B β q) ⟨malformedCode⟩
    let out := Classical.choice emitted
    let fault := Classical.choice (valueUnique parser (suc codeHere) z ![q] ⟨addHyp out f.not⟩ blocked)
    exact Derivation.explosion (sucNeZeroApply fault)
  obtain ⟨success⟩ := later
  exact ⟨disjunctionElimination (excludedMiddle f)
    (.implicationIntroduction success) (.implicationIntroduction invalid)⟩

#print axioms exact_CheckedFrameNilSource
#print axioms exact_ParsedFrameListCases

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameListProofV1
