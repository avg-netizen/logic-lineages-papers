module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextCellBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunLiftOwnProof

/-! Frozen target d7efcff56cd51a9dcfae7dcfab0ef7a9bc1f379f21fd25d5a9bec2b45656e758. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.InternalQuotientComparisonProof (equalToNext zeroLessSuccessor)
open ID1Completion.InternalSquareRootArithmeticSupportProof (rightSuccessor strictTrans strictWeakTrans)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawRunLiftOwnProof (headLess tailLess)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelRowsProofV1
  (exact_OpenStatWrappedFuelZero exact_OpenStatWrappedFuelStep)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1 (exact_OpenStatWrappedFuelCountWeak)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markPayload)
open Paper16AccessibilityMilestoneSharedExchangeContextCellBoundProofV1
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem cellInNode (tag field : OTerm α) :
    D B Γ (ltF field (rawCons tag (rawCons field z))) :=
  strictTrans field (rawCons field z) (rawCons tag (rawCons field z))
    (headLess field z) (tailLess tag (rawCons field z))

theorem exact_OpenWrappedFuelFloor : OpenWrappedFuelFloor := by
  intro B α Γ n cap bound report
  let mark := markPayload (suc cap)
  let initial : OTerm α := rootWitnessTerm mark
  have label : D B Γ (ltF (suc cap) mark) := cellInNode z (suc cap)
  have underMark : D B Γ (ltF cap mark) :=
    strictTrans cap (suc cap) mark ⟨equalToNext (refl cap)⟩ label
  have underInitial : D B Γ (ltF cap initial) :=
    strictTrans cap mark initial underMark (cellInNode z mark)
  have initialReport := exact_OpenStatWrappedFuelZero B α Γ cap
  have underBound := exact_OpenStatWrappedFuelCountWeak B α Γ z n cap initial bound
    ⟨zeroLessSuccessor n⟩ initialReport report
  exact rightSuccessor cap bound (strictWeakTrans cap initial bound underInitial underBound)

private theorem witnessWrapsWeak (count : Nat) (prior : OTerm α) :
    D B Γ (ltF prior (suc (witnessWraps count prior))) := by
  induction count with
  | zero => exact ⟨equalToNext (refl prior)⟩
  | succ count ih =>
    let middle := witnessWraps count prior
    have step : D B Γ (ltF middle (lambdaWitnessTerm middle)) := cellInNode (numeral 1) middle
    exact weakTrans prior middle (lambdaWitnessTerm middle) ih (rightSuccessor _ _ step)

private theorem packedBound (fields : List (OTerm α)) (prior : OTerm α)
    (bounded : ∀ t ∈ fields, D B Γ (ltF t (suc prior))) :
    D B Γ (ltF (packedBody fields) (suc (witnessWraps fields.length prior))) := by
  induction fields with
  | nil => exact ⟨zeroLessSuccessor prior⟩
  | cons head tail ih =>
    let middle := witnessWraps tail.length prior
    have h : D B Γ (ltF head (suc middle)) :=
      weakTrans head prior middle (bounded head (List.mem_cons_self))
        (witnessWrapsWeak tail.length prior)
    have t := ih (fun field mem => bounded field (List.mem_cons_of_mem head mem))
    exact rightSuccessor _ _
      (exact_OpenSparseCellLambdaBound B α Γ head (packedBody tail) middle h t)

private theorem advances (steps : Nat) (count cap prior : OTerm α)
    (report : D B Γ (programGraph wrappedFuelLoop prior ![count,cap])) :
    D B Γ (programGraph wrappedFuelLoop (witnessWraps steps prior) ![successorCount steps count,cap]) := by
  induction steps with
  | zero => exact report
  | succ steps ih =>
    exact exact_OpenStatWrappedFuelStep B α Γ (successorCount steps count) cap
      (witnessWraps steps prior) ih

theorem exact_OpenWrappedPackedFuel : OpenWrappedPackedFuel := by
  intro B α Γ fields tag count cap prior steps upper report tagBound fieldsBound
  let middle := witnessWraps fields.length prior
  have tagAtMiddle : D B Γ (ltF tag (suc middle)) :=
    weakTrans tag prior middle tagBound (witnessWrapsWeak fields.length prior)
  have fieldsAtMiddle := packedBound fields prior fieldsBound
  have final : D B Γ (ltF (rawCons tag (packedBody fields)) (suc (lambdaWitnessTerm middle))) :=
    rightSuccessor _ _ (exact_OpenSparseCellLambdaBound B α Γ tag (packedBody fields) middle
      tagAtMiddle fieldsAtMiddle)
  obtain ⟨computed⟩ := advances (fields.length + 1) count cap prior report
  obtain ⟨bound⟩ := final
  exact ⟨Derivation.conjunctionIntroduction computed bound⟩

#print axioms exact_OpenWrappedFuelFloor
#print axioms exact_OpenWrappedPackedFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelProofV1
