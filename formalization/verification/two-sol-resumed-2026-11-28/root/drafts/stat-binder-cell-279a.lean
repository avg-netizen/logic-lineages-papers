module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBinderCellBoundsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalPairingOrderArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingSumBoundsArithmeticProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAuxExchangeKeyChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target 8e28c65e3692f9b4745589d5b484d5e18c9769bf2a2969ff4e8701301b80e20a. All comparisons use original arithmetic rules. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBinderCellBoundsProofV1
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
open ID1Completion.InternalAdditionLawsProof (add addSucc)
open ID1Completion.InternalAdditionCancellationProof (associativity)
open ID1Completion.InternalMultiplicationLawsProof (congAddRight)
open ID1Completion.InternalSquareRootArithmetic (square)
open ID1Completion.InternalSquareRootArithmeticSupportProof
  (orderLeft orderRight squareCongr successorSquareExpansion rightSuccessor)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalUnpairArithmeticProof (leftWeakAdd)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd weakTrans)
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
open Paper16AccessibilityMilestoneCommonTupleStatBinderCellBoundsTargetsV1
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem pairUpper (p x y : OTerm α)
    (held : D B Γ (programGraph ID1Completion.InternalPairing.pairing p (Fin.cons x (Fin.cons y Fin.elim0)))) :
    D B Γ (ltF p (suc (pairTerm x (suc y)))) := by
  let sum := add x y
  let upper := add (square sum) sum
  have expansion := successorSquareExpansion (body := B) (Gamma := Γ) sum
  have first : D B Γ (ltF upper (suc (square (suc sum)))) := by
    obtain ⟨lower⟩ := addWeakLeft (square sum) sum (suc (add sum sum))
      (rightSuccessor sum (suc (add sum sum)) (leftWeakAdd sum sum))
    exact ⟨orderRight upper (congSuc (symm expansion)) lower⟩
  have squareToPair : D B Γ (ltF (square (suc sum)) (suc (pairTerm x (suc y)))) := by
    have eq : Derivation B Γ (ID1Completion.InternalTagArithmeticSyntaxProof.eqn
      (pairTerm x (suc y)) (add (square (suc sum)) x)) := by
      simpa only [pairTerm,square,sum] using congAddRight x (squareCongr (addSucc x y))
    obtain ⟨lower⟩ := leftWeakAdd (body := B) (Gamma := Γ) (square (suc sum)) x
    exact ⟨orderRight _ (congSuc (symm eq)) lower⟩
  have final := weakTrans upper (square (suc sum)) (pairTerm x (suc y)) first squareToPair
  apply formulaCases (ltF x y) (ltF p (suc (pairTerm x (suc y))))
  · have h : D B (ltF x y :: Γ) (ltF x y) := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨equals⟩ := lessValue p x y (withHyp held _) h
    have bound : D B (ltF x y :: Γ) (ltF (add (square y) x) (suc upper)) :=
      addWeakBoth (square y) (square sum) x sum
        (squareWeak y sum (rightWeakAdd x y)) (leftWeakAdd x y)
    obtain ⟨bounded⟩ := weakTrans (add (square y) x) upper (pairTerm x (suc y)) bound (withHyp final _)
    exact ⟨orderLeft _ (symm equals) bounded⟩
  · have h : D B ((ltF x y).not :: Γ) (ltF x y).not := ⟨Derivation.hypothesis List.mem_cons_self⟩
    obtain ⟨equals⟩ := nonLessValue p x y (withHyp held _) h
    have lessSquare := squareWeak (body := B) (Gamma := (ltF x y).not :: Γ) x sum (leftWeakAdd x y)
    obtain ⟨raw⟩ := addWeakRight (add (square x) x) (add (square sum) x) y
      (addWeakRight (square x) (square sum) x lessSquare)
    have bound : D B ((ltF x y).not :: Γ) (ltF (add (add (square x) x) y) (suc upper)) :=
      ⟨orderRight _ (congSuc (associativity (square sum) x y)) raw⟩
    obtain ⟨bounded⟩ := weakTrans (add (add (square x) x) y) upper (pairTerm x (suc y)) bound (withHyp final _)
    exact ⟨orderLeft _ (symm equals) bounded⟩

theorem exact_OpenDenseBinderGapBound : OpenDenseBinderGapBound := by
  intro B α Γ n h t held
  apply programCases ID1Completion.InternalPairing.pairing (Fin.cons h (Fin.cons t Fin.elim0)) _
  intro β j Δ p keep pair
  simp only [consTermRename,emptyRename] at pair
  have cell := renameInto held j Δ keep
  rw [consGraphRename] at cell
  obtain ⟨equal⟩ := valueUnique ID1Completion.InternalListCodec.consCode (n.relabel j) (suc p)
    (Fin.cons (h.relabel j) (Fin.cons (t.relabel j) Fin.elim0)) cell (consValue p _ _ pair)
  have weaker := pairUpper p (h.relabel j) (t.relabel j) pair
  obtain ⟨lower⟩ := successorWeak p (pairTerm (h.relabel j) (suc (t.relabel j))) weaker
  change D B Δ ((ltF n (suc (rawCons h (suc t)))).relabel j)
  simp only [orderRename,ID1Completion.InternalTagArithmeticSyntaxProof.sucRelabel,
    NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof.rawConsRename]
  exact ⟨orderLeft _ (symm equal) lower⟩

theorem exact_OpenBinderCellBelowLambda : OpenBinderCellBelowLambda := by
  intro B α Γ n d t inner cell inside
  have dense := exact_OpenDenseBinderGapBound B α Γ n d t cell
  have self : D B Γ (ltF d (suc d)) := ⟨equalToNext (refl d)⟩
  have afterTail := successorWeak t inner inside
  have innerWeak : D B Γ (ltF inner (suc (pairTerm inner z))) :=
    (exact_OpenRawConsBounds B α Γ inner z).1
  have innerNext := successorWeak inner (pairTerm inner z) innerWeak
  have tailNext := weakTrans (suc t) (suc inner) (rawCons inner z) afterTail innerNext
  have fields := exact_OpenSparseConsWeak B α Γ d d (suc t) (rawCons inner z) self tailNext
  have before := weakTrans n (rawCons d (suc t)) (rawCons d (rawCons inner z)) dense fields
  have parent : D B Γ (ltF (rawCons d (rawCons inner z)) (rawLambdaTerm d inner)) := by
    simpa only [rawLambdaTerm,packedBody] using
      (exact_OpenRawConsBounds B α Γ (numeral 2) (rawCons d (rawCons inner z))).2
  exact weakStrictTrans n (rawCons d (rawCons inner z)) (rawLambdaTerm d inner) before parent
#print axioms exact_OpenDenseBinderGapBound
#print axioms exact_OpenBinderCellBelowLambda
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatBinderCellBoundsProofV1
