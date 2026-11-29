module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionCancellationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphStepSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRangeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (trans symm congSuc addSucc addZero)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight)
open ID1Completion.InternalUnpairArithmeticProof (addStrictLeft)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (conjunctionRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename addRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1 (gapBounds)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem oneAdd (a : OTerm α) :
    Derivation B Γ (eqn (OrdinaryArithmetic.addTerm (suc z) a) (suc a)) :=
  trans (commutativity (suc z) a) (trans (addSucc a z) (congSuc (addZero a)))

private theorem advance (a b : OTerm α) (before : D B Γ (ltF a b)) :
    D B Γ (ltF (suc a) (suc b)) := by
  obtain ⟨added⟩ := addStrictLeft (suc z) a b before
  exact ⟨orderRight (suc a) (oneAdd b)
    (orderLeft (OrdinaryArithmetic.addTerm (suc z) b) (oneAdd a) added)⟩

theorem gapBoundsRename {β : Type} (amount cutoff position : OTerm α) (j : α → β) :
    (gapBounds amount cutoff position).relabel j =
      gapBounds (amount.relabel j) (cutoff.relabel j) (position.relabel j) := by
  simp only [gapBounds,conjunctionRename,orderRename,sucRelabel,addRelabel]

theorem exact_GapBoundsUnderBinder (amount cutoff position : OTerm α)
    (bounds : D B Γ (gapBounds amount cutoff position)) :
    D B Γ (gapBounds amount (suc cutoff) (suc position)) := by
  obtain ⟨pair⟩ := bounds
  have lower := advance cutoff (suc position) ⟨Derivation.conjunctionLeft pair⟩
  let limit := OrdinaryArithmetic.addTerm amount cutoff
  obtain ⟨upper⟩ := advance position (suc limit) ⟨Derivation.conjunctionRight pair⟩
  have changed : Derivation B Γ
      (eqn (suc (suc limit)) (suc (OrdinaryArithmetic.addTerm amount (suc cutoff)))) :=
    congSuc (symm (addSucc amount cutoff))
  obtain ⟨first⟩ := lower
  exact ⟨Derivation.conjunctionIntroduction first (orderRight (suc position) changed upper)⟩

#print axioms exact_GapBoundsUnderBinder

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRangeProofV1
