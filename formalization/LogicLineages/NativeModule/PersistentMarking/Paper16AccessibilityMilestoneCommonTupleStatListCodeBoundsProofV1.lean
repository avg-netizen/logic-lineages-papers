module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatListCodeBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingSumBoundsArithmeticProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target c5b22b66af5b95c1eb641c22b5093a3a754f0827b4a9f4cc8ef154c760b50d9f. All comparisons use original arithmetic rules. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatListCodeBoundsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique emptyRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalRecursionGraphStepSyntaxProof (consTermRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl symm trans congSuc)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalAdditionLawsProof (add associativity congAddLeft)
open ID1Completion.InternalAdditionCancellationProof (commutativity)
open ID1Completion.InternalMultiplicationLawsProof (mul distributivity)
open ID1Completion.InternalTagArithmeticSupportProof (addSucc)
open ID1Completion.InternalMultiplicationLawsProof (congAddRight)
open ID1Completion.InternalSquareRootArithmetic (square)
open ID1Completion.InternalSquareRootArithmeticSupportProof
  (orderLeft orderRight squareCongr squareAddExpansion successorSquareExpansion rightSuccessor)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalUnpairArithmeticProof (leftWeakAdd)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd weakTrans squareSelfWeak)
open ID1Completion.InternalPairingSumBoundsArithmeticProof (addWeakLeft addWeakRight successorWeak)
open ID1Completion.InternalOriginalPairingOrderArithmeticProof
  (formulaCases withHyp squareWeak addWeakBoth lessValue nonLessValue weakStrictTrans)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename consValue)
open NumberedWindowInternalAuxExchangeKeyChecks (exact_OpenRawConsBounds)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open SourceComputabilityFormulaSupportProof (numeral)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenSparseConsWeak)
open Paper16AccessibilityMilestoneCommonTupleStatListCodeBoundsTargetsV1
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem squarePlus (x y : OTerm α) :
    D B Γ (ltF (add (square x) y) (suc (square (add x y)))) := by
  let cross := add (mul x y) (add (mul y x) (square y))
  have tail := weakTrans (body := B) (Gamma := Γ) y (square y) (add (mul y x) (square y))
    (squareSelfWeak y) (rightWeakAdd (mul y x) (square y))
  have inside := weakTrans (body := B) (Gamma := Γ) y (add (mul y x) (square y)) cross tail
    (rightWeakAdd (mul x y) (add (mul y x) (square y)))
  have crossEq : Derivation B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn
      (add (mul x y) (mul y (add x y))) cross) := congAddLeft (mul x y) (distributivity y x y)
  have expansion := trans (squareAddExpansion x y) (congAddLeft (square x) crossEq)
  obtain ⟨bound⟩ := addWeakLeft (square x) y cross inside
  exact ⟨orderRight _ (congSuc (symm expansion)) bound⟩

private theorem pairUpper (p x y : OTerm α)
    (held : D B Γ (programGraph ID1Completion.InternalPairing.pairing p (Fin.cons x (Fin.cons y Fin.elim0)))) :
    D B Γ (ltF p (suc (pairTerm x y))) := by
  let sum := add x y
  apply formulaCases (ltF x y) (ltF p (suc (pairTerm x y)))
  · have h : D B (ltF x y :: Γ) (ltF x y) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨equals⟩ := lessValue p x y (withHyp held _) h
    obtain ⟨bound⟩ := addWeakRight (square y) (square sum) x
      (squareWeak y sum (rightWeakAdd x y))
    exact ⟨orderLeft _ (symm equals) bound⟩
  · have h : D B ((ltF x y).not :: Γ) (ltF x y).not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨equals⟩ := nonLessValue p x y (withHyp held _) h
    have squareBound := squarePlus (B := B) (Γ := (ltF x y).not :: Γ) x y
    obtain ⟨bound⟩ := addWeakRight (add (square x) y) (square sum) x squareBound
    have reorder : Derivation B ((ltF x y).not :: Γ) (ID1Completion.InternalTagArithmeticSyntaxProof.eqn
      (add (add (square x) x) y) (add (add (square x) y) x)) :=
      trans (associativity (square x) x y)
        (trans (congAddLeft (square x) (commutativity x y)) (symm (associativity (square x) y x)))
    exact ⟨orderLeft _ (symm equals) (orderLeft _ (symm reorder) bound)⟩

theorem exact_OpenDenseSparseCellBound : OpenDenseSparseCellBound := by
  intro B α Γ n h t held
  apply programCases ID1Completion.InternalPairing.pairing (Fin.cons h (Fin.cons t Fin.elim0)) _
  intro β j Δ p keep pair
  simp only [consTermRename,emptyRename] at pair
  have cell := renameInto held j Δ keep
  rw [consGraphRename] at cell
  obtain ⟨equal⟩ := valueUnique ID1Completion.InternalListCodec.consCode (n.relabel j) (suc p)
    (Fin.cons (h.relabel j) (Fin.cons (t.relabel j) Fin.elim0)) cell (consValue p _ _ pair)
  have weaker := pairUpper p (h.relabel j) (t.relabel j) pair
  obtain ⟨lower⟩ := successorWeak p (pairTerm (h.relabel j) (t.relabel j)) weaker
  change D B Δ ((ltF n (suc (rawCons h t))).relabel j)
  simp only [orderRename,ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel,
    NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.rawConsRename]
  exact ⟨orderLeft _ (symm equal) lower⟩

#print axioms exact_OpenDenseSparseCellBound
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatListCodeBoundsProofV1
