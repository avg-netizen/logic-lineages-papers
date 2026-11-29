module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingSumBoundsArithmeticProof

/-! Frozen target 46fb4cfba3ed49880fe2837f32d9df56f043172e04dad829f69a2806e7b74f38. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open ID1Completion.InternalTagArithmeticSupportProof (addZero addSucc congSuc trans)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalPairingSumBoundsArithmeticProof (addWeakRight successorWeak)
open ID1Completion.InternalSquareRootArithmetic (square)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (squareSelfWeak)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount)
open Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private def addNumeralRight (n : Nat) (t : OTerm α) :
    Derivation B Γ (eqn (add t (numeral n)) (successorCount n t)) := by
  induction n with
  | zero => exact addZero t
  | succ n ih => exact trans (addSucc t (numeral n)) (congSuc ih)

private def successorCountCongr (n : Nat) {a b : OTerm α}
    (same : Derivation B Γ (eqn a b)) :
    Derivation B Γ (eqn (successorCount n a) (successorCount n b)) := by
  induction n with
  | zero => exact same
  | succ n ih => exact congSuc ih

private theorem successorCountAdd (a b : Nat) (t : OTerm α) :
    successorCount a (successorCount b t) = successorCount (a + b) t := by
  induction a with
  | zero => simp only [successorCount,Nat.zero_add]
  | succ a ih => simp only [successorCount,Nat.succ_add,ih]

theorem exact_OpenSparseTagTailOffset : OpenSparseTagTailOffset := by
  intro tag B α Γ tail
  let h : OTerm α := numeral tag
  let s := add h tail
  have basic : D B Γ (ltF (add s h) (suc (pairTerm h tail))) :=
    addWeakRight s (square s) h (squareSelfWeak s)
  obtain ⟨withSuccessor⟩ := successorWeak (add s h) (pairTerm h tail) basic
  have literalLeft : Derivation B Γ (eqn s (successorCount tag tail)) :=
    trans (commutativity h tail) (addNumeralRight tag tail)
  have twice : Derivation B Γ
      (eqn (successorCount tag s) (successorCount (tag + tag) tail)) := by
    rw [← successorCountAdd tag tag tail]
    exact successorCountCongr tag literalLeft
  have computed := trans (addNumeralRight tag s) twice
  exact ⟨orderLeft (suc (rawCons h tail)) (congSuc computed) withSuccessor⟩

theorem exact_OpenSuccessorCountWeak : OpenSuccessorCountWeak := by
  intro count B α Γ a b weak
  induction count with
  | zero => exact weak
  | succ count ih =>
    exact successorWeak (successorCount count a) (successorCount count b) ih

#print axioms exact_OpenSparseTagTailOffset
#print axioms exact_OpenSuccessorCountWeak

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetProofV1
