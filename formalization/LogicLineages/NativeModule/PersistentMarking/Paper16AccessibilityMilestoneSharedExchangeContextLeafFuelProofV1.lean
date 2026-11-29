module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierShapeLeafProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsOpenProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairGraphProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunLiftOwnProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictForkRetapeProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumeralEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRecursionGraphExtensionSupportProof

/-! Frozen target 3ea7258cdf91a6c3ac8388f67f0745e72d89e8bfa6984a37a5500bcc85bd8188. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumeralEvaluationProof (actualOriginalNumeralEvaluation)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalQuotientComparisonProof (equalToNext zeroLessSuccessor)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderLeft orderRight strictWeakTrans rightSuccessor)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc refl symm trans)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open SourceComputabilityFormulaSupportProof (numeral)
open List.Vector
open NumberedWindowInternalCoverHeaderFieldsOpenProof (exact_OpenCoverHeaderFields)
open NumberedWindowInternalCoverSelectedValidityTargets (headerAt headersAt layout)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralStrictForkRetapeProof (exact_OpenStrictArrowRetape)
open NumberedWindowInternalSparsePair (fieldCons pairTerm)
open NumberedWindowInternalSparsePairChecks (exact_FieldConsValue)
open NumberedWindowInternalSparsePairGraphProof (consEquation)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunLiftOwnProof (tailLess)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCarrierShapeLeafProofV2 (headersCases)
open Paper16AccessibilityMilestoneCommonTupleStatSparseBoundsProofV1 (exact_OpenSparseConsWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1 (exact_OpenStatWrappedFuelCountWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
  (exact_OpenStatWrappedFuelZero wrappedFuelBaseWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneCommonTupleStatWitnessBaseBoundsProofV1
  (exact_OpenRootWitnessWeak exact_OpenMarkWitnessFuelBase)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)
open Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelTargetsV1

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_OpenContextHeaderMin : OpenContextHeaderMin := by
  intro B α Γ q headers
  let goal := ltF (numeral 1) q
  apply headersCases layout q goal headers
  intro tag arity listed
  let H := headerAt tag arity q
  apply exact_OpenCoverHeaderFields tag arity B α (H :: Γ) q goal
    ⟨Derivation.hypothesis List.mem_cons_self⟩
  intro β j Δ fields keep length _ shape
  have positive : 0 < arity := by
    simp only [layout,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
    rcases listed with h | h | h | h | h | h | h <;> omega
  cases fields with
  | nil => simp at length; omega
  | cons a as =>
    let sp := packedBody (a :: as)
    let node := rawCons (numeral tag) sp
    have live : D B Δ (ltF z sp) := ⟨zeroLessSuccessor (pairTerm a (packedBody as))⟩
    have one : D B Δ (ltF (numeral 1) (suc sp)) := successorOrder z sp live
    have upper : D B Δ (ltF (suc sp) (suc node)) := successorOrder sp node (tailLess (numeral tag) sp)
    obtain ⟨small⟩ := strictWeakTrans (numeral 1) (suc sp) node one upper
    obtain ⟨same⟩ := shape
    simp only [goal,orderRename,numeralRename]
    exact ⟨orderRight _ (symm same) small⟩

private theorem numeralLess (a b : Nat) (less : a < b) :
    D B Γ (ltF (numeral a : OTerm α) (numeral b)) := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => omega
      | succ b => exact ⟨zeroLessSuccessor (numeral b)⟩
  | succ a ih =>
      cases b with
      | zero => omega
      | succ b => exact successorOrder (numeral a) (numeral b) (ih b (Nat.lt_of_succ_lt_succ less))

private theorem literalCell (a b : Nat) :
    D B Γ (eqn (numeral (NumberedWindowPairAlgorithm.pair a b + 1) : OTerm α)
      (rawCons (numeral a) (numeral b))) := by
  have original := actualOriginalNumeralEvaluation B 2 fieldCons (a ::ᵥ b ::ᵥ nil) α
  rw [exact_FieldConsValue] at original
  obtain ⟨computed⟩ := original
  have inputs : (fun i : Fin 2 => (numeral ((a ::ᵥ b ::ᵥ nil).get i) : OTerm α)) =
      ![numeral a,numeral b] := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i
  rw [inputs] at computed
  refine consEquation (numeral (NumberedWindowPairAlgorithm.pair a b + 1)) (numeral a) (numeral b) ?_
  unfold programGraph
  exact ⟨weakenClosed computed Γ⟩

private theorem emptyPayloadBase (tag : Nat) (allowed : tag ≤ 7) :
    D B Γ (ltF (rawCons (numeral tag) z) (suc (markPayload (numeral 3)))) := by
  have tagBound : D B Γ (ltF (numeral tag) (suc (numeral 7))) := numeralLess tag 8 (by omega)
  have zero : D B Γ (ltF (z : OTerm α) (suc z)) := ⟨equalToNext (refl z)⟩
  have initial := exact_OpenSparseConsWeak B α Γ (numeral tag) (numeral 7) z z tagBound zero
  obtain ⟨small⟩ := literalCell (B := B) (Γ := Γ) 7 0
  have hs : Derivation B Γ (eqn (numeral 57) (rawCons (numeral 7) z)) := small
  have hb : D B Γ (eqn (numeral 13) (rawCons (numeral 3) z)) := literalCell 3 0
  have ha : D B Γ (eqn (numeral 170) (rawCons z (numeral 13))) := literalCell 0 13
  obtain ⟨ha⟩ := ha
  obtain ⟨hb⟩ := exact_OpenStrictArrowRetape z (numeral 13) z (rawCons (numeral 3) z) ⟨refl z⟩ hb
  have target : Derivation B Γ (eqn (numeral 170) (markPayload (numeral 3))) := trans ha hb
  obtain ⟨cmp⟩ := numeralLess (B := B) (Γ := Γ) (α := α) 57 171 (by decide)
  have payload : D B Γ (ltF (rawCons (numeral 7) z) (suc (markPayload (numeral 3)))) :=
    ⟨orderRight _ (congSuc target) (orderLeft _ hs cmp)⟩
  exact weakTrans _ _ _ initial payload

theorem exact_OpenContextEmptyLeafFuel : OpenContextEmptyLeafFuel := by
  intro tag B α Γ incoming n cap bound allowed capMin shape funds
  let word : OTerm α := rootWitnessTerm (rawCons (numeral tag) z)
  let floor : OTerm α := rootWitnessTerm (markPayload (numeral 3))
  let initial : OTerm α := rootWitnessTerm (markPayload (suc cap))
  have one := exact_OpenRootWitnessWeak B α Γ (rawCons (numeral tag) z) (markPayload (numeral 3))
    (emptyPayloadBase tag allowed)
  have monotone := wrappedFuelBaseWeak (B := B) (Γ := Γ) (numeral 2) cap capMin
  have start := exact_OpenStatWrappedFuelZero B α Γ cap
  have finish := exact_OpenStatWrappedFuelCountWeak B α Γ z n cap initial bound
    ⟨zeroLessSuccessor n⟩ start funds
  obtain ⟨ordered⟩ := weakTrans word initial bound (weakTrans word floor initial one monotone) finish
  obtain ⟨same⟩ := shape
  exact ⟨orderLeft _ (symm same) ordered⟩

theorem exact_OpenContextMarkLeafFuel : OpenContextMarkLeafFuel := by
  intro B α Γ incoming stamp n cap bound stampCap shape funds
  let word := rootWitnessTerm (markPayload stamp)
  let initial := rootWitnessTerm (markPayload (suc cap))
  have one := exact_OpenMarkWitnessFuelBase B α Γ stamp cap
    (rightSuccessor stamp (suc cap) stampCap)
  have start := exact_OpenStatWrappedFuelZero B α Γ cap
  have finish := exact_OpenStatWrappedFuelCountWeak B α Γ z n cap initial bound
    ⟨zeroLessSuccessor n⟩ start funds
  obtain ⟨ordered⟩ := weakTrans word initial bound one finish
  obtain ⟨same⟩ := shape
  exact ⟨orderLeft _ (symm same) ordered⟩

#print axioms exact_OpenContextHeaderMin
#print axioms exact_OpenContextEmptyLeafFuel
#print axioms exact_OpenContextMarkLeafFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextLeafFuelProofV1
