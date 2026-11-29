module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextCellBoundTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof

/-! Frozen target 1569e76b85708a7c7cf951afc85e33689b1c51b26e8c8855558d3895fba83446. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextCellBoundProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (addZero congSuc symm trans)
open ID1Completion.InternalAdditionLawsProof (add leftSuccessor leftZero)
open ID1Completion.InternalMultiplicationLawsProof (congAddRight)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof (weakStrictTrans)
open ID1Completion.InternalPairingSumBoundsArithmeticProof (addWeakRight)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalSquareRootArithmetic (square interval)
open ID1Completion.InternalSquareRootArithmeticSupportProof
  (orderRight squareCongr squareStrictMonotonicity strictWeakTrans)
open ID1Completion.InternalUnpairArithmeticProof (leftWeakAdd offsetInterval)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (squareSelfWeak weakTrans)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenSparseConsWeak)
open Paper16AccessibilityMilestoneSharedExchangeContextCellBoundTargetsV1

theorem exact_OpenSparseCellLambdaBound : OpenSparseCellLambdaBound := by
  intro B α Γ head tail bound hHead hTail
  let twice := add bound bound
  let inner := rawCons bound z
  let nextSum := add (suc z) inner
  have diagonal : D B Γ (interval twice (pairTerm bound bound)) :=
    offsetInterval twice bound (weakTrans bound twice (add twice twice)
      (leftWeakAdd bound bound) (leftWeakAdd twice twice))
  have innerEq : Derivation B Γ (eqn inner (suc (add (square bound) bound))) :=
    congSuc (congAddRight bound (squareCongr (addZero bound)))
  obtain ⟨twiceBelow⟩ := addWeakRight (body := B) (Gamma := Γ)
    bound (square bound) bound (squareSelfWeak bound)
  have innerBelow : D B Γ (ltF twice inner) :=
    ⟨orderRight twice (symm innerEq) twiceBelow⟩
  have nextEq : Derivation B Γ (eqn nextSum (suc inner)) :=
    trans (leftSuccessor z inner) (congSuc (leftZero inner))
  have nextBelow : D B Γ (ltF (suc twice) nextSum) :=
    (successorOrder twice inner innerBelow).map (orderRight (suc twice) (symm nextEq))
  obtain ⟨between⟩ := strictWeakTrans (pairTerm bound bound) (square nextSum)
    (pairTerm (suc z) inner)
    (ID1Completion.InternalSquareRootArithmeticSupportProof.strictTrans
      (pairTerm bound bound) (square (suc twice)) (square nextSum)
      (diagonal.map Derivation.conjunctionRight)
      (squareStrictMonotonicity (suc twice) nextSum nextBelow))
    (leftWeakAdd (square nextSum) (suc z))
  have boundedCell := exact_OpenSparseConsWeak B α Γ head bound tail bound hHead hTail
  have diagonalBelow : D B Γ (ltF (rawCons bound bound) (lambdaWitnessTerm bound)) :=
    successorOrder (pairTerm bound bound) (pairTerm (suc z) inner) ⟨between⟩
  exact weakStrictTrans (rawCons head tail) (rawCons bound bound)
    (lambdaWitnessTerm bound) boundedCell diagonalBelow

#print axioms exact_OpenSparseCellLambdaBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextCellBoundProofV1
