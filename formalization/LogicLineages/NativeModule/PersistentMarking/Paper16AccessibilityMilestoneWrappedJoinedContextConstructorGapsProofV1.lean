module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextConstructorGapsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFocusBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFieldFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2

/-! Frozen target 6a7afdfa. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextConstructorGapsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor strictTrans)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardTargetsV1 (slotWitnessTag)
open Paper16AccessibilityMilestoneSharedExchangeContextFieldFuelProofV1
  (exact_OpenContextSpineField exact_OpenContextSpineBudget exact_OpenContextNodeTagBound)
open Paper16AccessibilityMilestoneSharedExchangeContextFocusBoundProofV1 (exact_OpenContextFocusBounds)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedContextConstructorGapsTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem witnessTagWeak (numbered extras : Bool) :
    D B Γ (ltF (numeral (slotWitnessTag numbered extras) : OTerm α)
      (suc (numeral (if numbered then 5 else 4)))) := by
  have twoFour : D B Γ (ltF (numeral 2 : OTerm α) (suc (numeral 4))) := by
    exact rightSuccessor _ _ (rightSuccessor _ _ ⟨equalToNext (refl (numeral 2))⟩)
  have threeFive : D B Γ (ltF (numeral 3 : OTerm α) (suc (numeral 5))) := by
    exact rightSuccessor _ _ (rightSuccessor _ _ ⟨equalToNext (refl (numeral 3))⟩)
  have fourFive : D B Γ (ltF (numeral 4 : OTerm α) (suc (numeral 5))) := by
    exact rightSuccessor _ _ ⟨equalToNext (refl (numeral 4))⟩
  cases numbered <;> cases extras
  · exact twoFour
  · exact twoFour
  · exact threeFive
  · exact fourFive

theorem exact_OpenConstructorFrameFuelGaps : OpenConstructorFrameFuelGaps := by
  intro B α Γ numbered extras q r h written stamp fixed left right position a b count cap
    qShape rShape focused qN rN capCount
  let tag := if numbered then 5 else 4
  let fields (moving : OTerm α) := if numbered then
    if extras then [h,written,stamp,fixed,moving] else [h,written,stamp,moving,fixed]
    else [h,moving]
  have literal (raw moving : OTerm α)
      (held : D B Γ (eqn raw (slotParent numbered extras h written stamp fixed moving))) :
      D B Γ (eqn raw (rawCons (numeral tag) (packedBody (fields moving)))) := by
    cases numbered <;> cases extras <;> exact held
  have gap (raw moving x : OTerm α)
      (held : D B Γ (eqn raw (rawCons (numeral tag) (packedBody (fields moving)))))
      (xField : D B Γ (ltF x moving)) (room : D B Γ (ltF raw (suc count))) :
      D B Γ (ltF (successorCount 3 x) (suc count)) := by
    have member : moving ∈ fields moving := by cases numbered <;> cases extras <;> simp [fields]
    have inside := exact_OpenContextSpineField B α Γ (fields moving) moving member
    have amount : 3 ≤ tag+tag+1 := by cases numbered <;> decide
    exact exact_OpenContextSpineBudget tag 3 B α Γ (fields moving) x raw count amount held
      (rightSuccessor _ _ (strictTrans x moving _ xField inside)) room
  have shapesL := literal q left qShape
  have shapesR := literal r right rShape
  have slots := exact_OpenContextFocusBounds B α Γ position left right a b focused
  have parentTag := exact_OpenContextNodeTagBound tag B α Γ (fields left) q count shapesL qN
  have offset := weakTrans (numeral (slotWitnessTag numbered extras)) (numeral tag) cap
    (witnessTagWeak numbered extras) (weakTrans (numeral tag) count cap parentTag capCount)
  exact ⟨gap q left a shapesL (andL slots) qN,
    gap r right b shapesR (andL (andR slots)) rN,
    gap q left position shapesL (andL (andR (andR slots))) qN, offset⟩

#print axioms exact_OpenConstructorFrameFuelGaps

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextConstructorGapsProofV1
