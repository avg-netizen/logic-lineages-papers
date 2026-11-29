module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestCompositionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Proofs of the frozen open-term laws `OpenHeadTest`, `OpenHeadFrontLeafReject`,
`OpenHeadFrontLeafBottom`, `OpenHeadOtherReject`
(`Paper16AccessibilityMilestoneSourceFrontTargetsV2`; Fable D2, 28 November 2026). Templates:
`NumberedWindowInternalLiteralLambdaFallbackForceProof.exact_OpenLambdaHeaderTest`,
`NumberedWindowInternalLiteralAuxRootLeafOpenProof`,
`NumberedWindowInternalLiteralAtomicRawGuardOpenProof.exact_OpenLiteralAtomicRawUnderlying`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontOpenProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalControlGraphSupportProof (programRename compositionValue valueUnique)
open ID1Completion.InternalAcceptance (branch conjunction constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim successorBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue conjunctionRecover)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestCompositionProof (equalitySelf)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeProof (optionGraphCases)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (z suc unary)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

/-- An accepted (successor) value of the constant-zero program is absurd. -/
theorem zeroAccepted (xs : Fin 3 → OTerm α) (n : OTerm α)
    (held : D B Γ (programGraph (constantZero 3) (suc n) xs)) : D B Γ (⊥ : Formula α) := by
  obtain ⟨bad⟩ := valueUnique (constantZero 3) (suc n) z xs held (constantZeroValue xs)
  exact ⟨sucNeZeroApply bad⟩

theorem exact_OpenHeadTest : OpenHeadTest := by
  intro k B α Γ q w r head
  let gate : Program 1 := .composition equalityTest ![cellHead,literal 1 k]
  have good : D B Γ (unary gate (suc z) q) := by
    apply compositionValue equalityTest ![cellHead,literal 1 k] (suc z) ![q]
      ![numeral k,numeral k] (equalitySelf (numeral k))
    intro j
    exact Fin.cases head (Fin.cases (literalGraph k ![q]) (fun e => Fin.elim0 e)) j
  exact onTape gate 0 (suc z) ![q,w,r] good

theorem exact_OpenHeadFrontLeafReject : OpenHeadFrontLeafReject := by
  intro leaf tag small B α Γ xs low held
  simp only [headFrontLeaf,if_pos small] at held
  rcases low with one | two
  · exact zeroAccepted xs z (successorBranchElim (headTest 1)
      (branch (headTest 2) (leaf tag) (constantZero 3)) (constantZero 3) (suc z) z xs one held)
  · apply optionGraphCases (headTest 1) xs (⊥ : Formula α)
    · intro β j Δ keep zero
      let ys : Fin 3 → OTerm β := fun k => (xs k).relabel j
      have same := renameInto held j Δ keep
      simp only [bit,programRename,sucRelabel,zRelabel] at same
      have second := renameInto two j Δ keep
      simp only [bit,programRename,sucRelabel,zRelabel] at second
      have inner := zeroBranchElim (headTest 1)
        (branch (headTest 2) (leaf tag) (constantZero 3)) (constantZero 3) (suc z) ys zero same
      exact zeroAccepted ys z (successorBranchElim (headTest 2) (leaf tag) (constantZero 3)
        (suc z) z ys second inner)
    · intro β j Δ pred keep yes
      let ys : Fin 3 → OTerm β := fun k => (xs k).relabel j
      have same := renameInto held j Δ keep
      simp only [bit,programRename,sucRelabel,zRelabel] at same
      exact zeroAccepted ys z (successorBranchElim (headTest 1)
        (branch (headTest 2) (leaf tag) (constantZero 3)) (constantZero 3) (suc z) pred ys yes same)

theorem exact_OpenHeadFrontLeafBottom : OpenHeadFrontLeafBottom := by
  intro leaf B α Γ xs held
  obtain ⟨both⟩ := conjunctionRecover (leaf 7) targetBottomShape xs held
  exact ⟨⟨Derivation.conjunctionLeft both⟩,⟨Derivation.conjunctionRight both⟩⟩

theorem exact_OpenHeadOtherReject : OpenHeadOtherReject := by
  intro other B α Γ xs n one held
  exact zeroAccepted xs n
    (successorBranchElim (headTest 1) other (constantZero 3) (suc n) z xs one held)

#print axioms exact_OpenHeadTest
#print axioms exact_OpenHeadFrontLeafReject
#print axioms exact_OpenHeadFrontLeafBottom
#print axioms exact_OpenHeadOtherReject

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontOpenProofV2
