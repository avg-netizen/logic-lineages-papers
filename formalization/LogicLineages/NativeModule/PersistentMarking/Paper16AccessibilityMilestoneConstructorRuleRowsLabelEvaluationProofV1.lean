module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeNumericFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof

/-! Numeric evaluation of the exact finite label and address tests. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (conjunction constantZero)
open InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation projectionEvaluation)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo vectorThree exactEqualityEvaluation)
open InternalLessThan (ltTest)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedWindowAtomicPositiveTargets (packedAddress)
open NumberedWindowInternalAtomicApplicationShape (addressEmitter)
open NumberedWindowInternalAtomicApplicationShapeNumericFieldsProof (exactEmitters)
open NumberedWindowInternalFreshProbeDispatchProgram (afterPredecessor)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (compositeOne predEvaluation)
open NumberedWindowInternalSparsePathEnvelope (run)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (scratchBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (ordinaryHeader numberedHeader finiteLabelValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationTargetsV1

private theorem evaluateTwo {n : Nat} (p : Program 2) (a b : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) xs =
      evaluate p (evaluate a xs ::ᵥ evaluate b xs ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem evaluateThree {n : Nat} (p : Program 3) (a b c : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p ![a,b,c]) xs =
      evaluate p (evaluate a xs ::ᵥ evaluate b xs ::ᵥ evaluate c xs ::ᵥ nil) := by
  rw [evaluate,vectorThree] <;> rfl

private theorem addressAt (L : Program 3) (xs : List.Vector Nat 5) (side : Fin 5) (k : Nat)
    (least : evaluate L (xs.get 0 ::ᵥ xs.get 1 ::ᵥ xs.get side ::ᵥ nil) = k+1) :
    evaluate (endpointAddress L side) xs = packedAddress (xs.get 0) (xs.get 1) k := by
  rw [endpointAddress,evaluateThree,afterPredecessor,compositeOne,predEvaluation,evaluateThree]
  simpa only [projectionEvaluation,least,Nat.pred_succ] using exactEmitters.1 (xs.get 0) (xs.get 1) k

theorem exact_CanonicalEndpointEvaluation : CanonicalEndpointEvaluation := by
  intro L test ctx ty q w r a b before after
  let xs : List.Vector Nat 5 := ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil
  have left : evaluate (endpointAddress L 4) xs = packedAddress ctx ty b :=
    addressAt L xs 4 b after
  have right : evaluate (endpointAddress L 2) xs = packedAddress ctx ty a :=
    addressAt L xs 2 a before
  change evaluate (atCanonicalEndpoints L test) xs = _
  rw [atCanonicalEndpoints,evaluateTwo,left,right]

private theorem endpointValue (p : Program 1) (i : Fin 2) (xs : List.Vector Nat 2) :
    evaluate (atEndpoint p i) xs = run p (xs.get i) := by
  rw [atEndpoint,evaluate,vectorOne]
  rfl

private theorem equalCoordinates (p : Program 1) (y x : Nat) (h : run p y = run p x) :
    evaluate (compareValues equalityTest p) (y ::ᵥ x ::ᵥ nil) = 1 := by
  rw [compareValues,evaluateTwo,endpointValue,endpointValue,exactEqualityEvaluation]
  exact if_pos h

private theorem lessCoordinates (p : Program 1) (y x : Nat) (h : run p y < run p x) :
    evaluate (compareValues ltTest p) (y ::ᵥ x ::ᵥ nil) = 1 := by
  rw [compareValues,evaluateTwo,endpointValue,endpointValue,exactLessThanEvaluation]
  exact if_pos h

private theorem bothOne (p q : Program 2) (xs : List.Vector Nat 2)
    (h : evaluate p xs = 1) (g : evaluate q xs = 1) :
    evaluate (conjunction p q) xs = 1 := by
  rw [conjunctionEvaluation]
  exact if_pos ⟨h,g⟩

private theorem eitherOne (p q : Program 2) (xs : List.Vector Nat 2)
    (h : evaluate p xs = 1 ∨ evaluate q xs = 1) :
    evaluate (either p q) xs = 1 := by
  rw [either,evalBranch,evalNormalize,evalNormalize]
  have one : evaluate (InternalLessThan.constantOne 2) xs = 1 := rfl
  rcases h with left | right
  · simp [left,one]
  · by_cases left : evaluate p xs = 1 <;> simp [left,right,one]

theorem exact_LabelGateEvaluation : LabelGateEvaluation := by
  intro i slot types Q y x shared
  let xs : List.Vector Nat 2 := y ::ᵥ x ::ᵥ nil
  let baseScratch := scratchBag i slot types false
  let extraScratch := scratchBag i slot types true
  let p := atEndpoint numberedHeader 0
  let a := atEndpoint ordinaryHeader 1
  let b := conjunction (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue)
  have same := equalCoordinates baseScratch y x shared.baseScratch
  have numberedY : evaluate p xs = 1 := (endpointValue numberedHeader 0 xs).trans shared.numbered
  have earlier (h : evaluate (either a b) xs = 1) :
      evaluate (expectedLabelEarlier Q) xs = 1 :=
    bothOne (rankSame Q) (conjunction (baseSame Q) labelEarlier) xs
      (equalCoordinates Q.rank y x shared.rank)
      (bothOne (baseSame Q) labelEarlier xs (equalCoordinates Q.base y x shared.base)
        (bothOne p (either a b) xs numberedY h))
  constructor
  · intro ordinary empty
    have ordinaryX : evaluate a xs = 1 := (endpointValue ordinaryHeader 1 xs).trans ordinary
    have emptyY : evaluate (atEndpoint (emptyScratchTest extraScratch) 0) xs = 1 := by
      rw [endpointValue]
      change evaluate (emptyScratchTest extraScratch) (y ::ᵥ nil) = 1
      rw [emptyScratchTest,evaluateTwo,exactEqualityEvaluation]
      exact if_pos empty
    exact bothOne (expectedLabelEarlier Q)
      (conjunction (compareValues equalityTest baseScratch) (atEndpoint (emptyScratchTest extraScratch) 0))
      xs (earlier (eitherOne a b xs (Or.inl ordinaryX)))
      (bothOne (compareValues equalityTest baseScratch) (atEndpoint (emptyScratchTest extraScratch) 0)
        xs same emptyY)
  · intro numbered smaller extra
    have numberedX : evaluate (atEndpoint numberedHeader 1) xs = 1 :=
      (endpointValue numberedHeader 1 xs).trans numbered
    have lower : evaluate b xs = 1 :=
      bothOne (atEndpoint numberedHeader 1) (compareValues ltTest finiteLabelValue) xs numberedX
        (lessCoordinates finiteLabelValue y x smaller)
    exact bothOne (expectedLabelEarlier Q)
      (conjunction (compareValues equalityTest baseScratch) (compareValues equalityTest extraScratch))
      xs (earlier (eitherOne a b xs (Or.inr lower)))
      (bothOne (compareValues equalityTest baseScratch) (compareValues equalityTest extraScratch)
        xs same (equalCoordinates extraScratch y x extra))

#print axioms exact_CanonicalEndpointEvaluation
#print axioms exact_LabelGateEvaluation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelEvaluationProofV1
