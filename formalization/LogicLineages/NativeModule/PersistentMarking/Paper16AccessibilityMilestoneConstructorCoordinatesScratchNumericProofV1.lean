module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalNumericListSortNativeStatementChecks
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalDirectBoundaryNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof

/-! Direct executable calibration, including both codecs of the same bag. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalListCodecEvaluationProof (consEvaluation)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorTwo)
open ID1Completion.InternalRawListRecursionEvaluationProof (actualRawListRecursionEvaluation)
open ID1Completion.SourceComputabilityCompletion.OriginalNumericListSortNativeStatementChecks
  (exact_native_calibration)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowAtomicRawStepFieldProof (unpackPacked)
open NumberedWindowInternalDirectBoundaryNumericProof (exact_TypedScratchNumeric)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFunctionalRawRepackNumericProof (exact_FunctionalRawRepackOnList)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ParsedPayloadOnList)
open NumberedWindowInternalSparsePathEnvelope (applyUnary run)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericTargetsV1

private theorem evaluateTwo {n : Nat} (p : Program 2) (a b : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) xs =
      evaluate p (evaluate a xs ::ᵥ evaluate b xs ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem evaluateApply (p q : Program 1) (x : Nat) :
    evaluate (applyUnary p q) (x ::ᵥ nil) = evaluate p (evaluate q (x ::ᵥ nil) ::ᵥ nil) :=
  applyValue p q x

private theorem slotAt (L : Program 3) (types : List Nat) (ctx seed tail : Nat) :
    evaluate (slotAddress L types) (seed ::ᵥ tail ::ᵥ ctx ::ᵥ nil) =
      evaluate (childAddress L types) (ctx ::ᵥ seed ::ᵥ nil) := by
  rw [slotAddress,evaluateTwo]
  rfl

private theorem prependAt (L : Program 3) (types : List Nat) (ctx seed tail : Nat) :
    evaluate (prependSlot L types) (seed ::ᵥ tail ::ᵥ ctx ::ᵥ nil) =
      let addr := evaluate (childAddress L types) (ctx ::ᵥ seed ::ᵥ nil)
      if addr = 0 then tail else 1 + Nat.pair addr tail := by
  unfold prependSlot
  rw [evalBranch,evaluateTwo,slotAt]
  rw [show evaluate (.projection 1) (seed ::ᵥ tail ::ᵥ ctx ::ᵥ nil) = tail from rfl]
  rw [consEvaluation]

theorem exact_AddressSlotsOnSeeds : AddressSlotsOnSeeds := by
  intro L types seeds ctx
  rw [addressSlots,actualRawListRecursionEvaluation,numbersRoundTrip]
  change seeds.foldr (fun seed tail => evaluate (prependSlot L types) (seed ::ᵥ tail ::ᵥ ctx ::ᵥ nil)) 0 =
    numbersNumber (mappedSlots L types ctx seeds)
  induction seeds with
  | nil => rfl
  | cons seed seeds ih =>
    rw [List.foldr_cons,prependAt,ih]
    simp only [mappedSlots,List.map_cons,List.filter_cons]
    by_cases empty : evaluate (childAddress L types) (ctx ::ᵥ seed ::ᵥ nil) = 0
    · simp [empty]
    · simp [empty,numbersNumber,Nat.one_add]

theorem exact_ConstructorBagOnFields : ConstructorBagOnFields := by
  intro i test L types extras x ctx seeds scalarFit context fields all
  let xs : List.Vector Nat 1 := x ::ᵥ nil
  let slots := if extras then extraSlots else baseSlots
  let addresses := mappedSlots L types ctx seeds
  let sorted := addresses.insertionSort (· ≤ ·)
  let candidate := candidateScratch L types slots
  have sortedAccepted : sorted.all test = true := by
    rw [List.all_eq_true] at all ⊢
    have perm := List.perm_insertionSort (· ≤ ·) addresses
    exact fun a found => all a (perm.mem_iff.mp found)
  have parsed : evaluate (applyUnary parsedPayload slots) xs =
      numbersNumber seeds := by
    change evaluate (applyUnary parsedPayload slots) (x ::ᵥ nil) = _
    rw [evaluateApply]
    change evaluate parsedPayload (evaluate slots xs ::ᵥ nil) = _
    rw [fields]
    exact exact_ParsedPayloadOnList _ seeds (unpackPacked seeds)
  have kept : evaluate candidate xs = numbersNumber sorted := by
    unfold candidate candidateScratch
    rw [evaluateApply]
    change evaluate _ (evaluate (.composition (addressSlots L types)
      ![NumberedWindowInternalSparsePathEnvelope.applyUnary parsedPayload slots,
        NumberedWindowInternalFreshProbeParsedEmitter.rawContext]) xs ::ᵥ nil) = _
    rw [evaluateTwo,parsed,context,exact_AddressSlotsOnSeeds]
    exact exact_native_calibration addresses
  have observed : evaluate (scratchBag i L types extras) xs = numbersNumber sorted := by
    unfold scratchBag checkedScratch
    change evaluate (ID1Completion.InternalAcceptance.branch
      (NumberedWindowInternalSparsePathEnvelope.applyUnary (NumberedWindowInternalDirectBoundaryGuardsTargets.typedScratch i) candidate)
      (ID1Completion.InternalAcceptance.constantZero 1) candidate) xs = _
    rw [evalBranch,evaluateApply,kept,exact_TypedScratchNumeric i test scalarFit,sortedAccepted]
    rfl
  refine ⟨observed,?_⟩
  rw [coordinateBag,evaluateApply,observed]
  exact exact_FunctionalRawRepackOnList sorted

#print axioms exact_AddressSlotsOnSeeds
#print axioms exact_ConstructorBagOnFields

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericProofV1
