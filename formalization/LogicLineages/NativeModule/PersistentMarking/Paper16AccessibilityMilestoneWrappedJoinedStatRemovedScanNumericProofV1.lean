module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardNumericProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverCartesianFoldNumericThinProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecEvaluationProof

/-! Frozen target SHA-256 459b1fd43c9d3de91013d9b62c9ceba60b32f5eb75522ba729db1b353f64fb2b. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanNumericProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorTwo)
open ID1Completion.InternalLessThanEvaluationProof (exactLessThanEvaluation)
open ID1Completion.InternalListCodecEvaluationProof (consEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowInternalCoverCartesianFoldNumericThinProof (exact_CartesianFoldValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (failedCopy)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardNumericProofV1 (exact_NumericCopyGuard)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1

private def successes (p : Program 2) (a r : Nat) : List Nat :=
  if evaluate p (r ::ᵥ a ::ᵥ nil) = 1 then [0] else []

private theorem blockValue (p : Program 2) (r : Nat) (params : List.Vector Nat 1) :
    evaluate (statRemovalBlock p) (r ::ᵥ params) = numbersNumber (successes p (params.get 0) r) := by
  have tape : params = params.get 0 ::ᵥ nil := by
    apply List.Vector.ext
    intro i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [tape]
  change evaluate (statRemovalBlock p) (r ::ᵥ params.get 0 ::ᵥ nil) =
    numbersNumber (successes p (params.get 0) r)
  rw [statRemovalBlock,evalBranch,evalNormalize]
  by_cases hit : evaluate p (r ::ᵥ params.get 0 ::ᵥ nil) = 1
  · simp only [successes,hit,if_true,Nat.one_ne_zero,if_false,failedCopy,evaluate,vectorTwo]
    change evaluate ID1Completion.InternalListCodec.consCode (0 ::ᵥ 0 ::ᵥ nil) = _
    rw [consEvaluation]
    rfl
  · simp only [successes,hit,if_false,if_true,numbersNumber]
    rfl

private theorem nonempty (p : Program 2) (a : Nat) (removed : List Nat) :
    0 < numbersNumber (removed.flatMap (successes p a)) ↔
      removed.any (fun r => evaluate p (r ::ᵥ a ::ᵥ nil) == 1) = true := by
  induction removed with
  | nil => simp [numbersNumber]
  | cons r tail ih =>
    by_cases hit : evaluate p (r ::ᵥ a ::ᵥ nil) = 1
    · simp [List.flatMap_cons,successes,hit,numbersNumber]
    · simpa [List.flatMap_cons,successes,hit] using ih

private theorem someValue (p : Program 2) (a : Nat) (removed : List Nat) :
    evaluate (someStatRemoved p) (a ::ᵥ numbersNumber removed ::ᵥ nil) =
      (removed.any (fun r => evaluate p (r ::ᵥ a ::ᵥ nil) == 1)).toNat := by
  let xs := a ::ᵥ numbersNumber removed ::ᵥ nil
  have found : evaluate (statRemovalMatches p) xs = numbersNumber (removed.flatMap (successes p a)) := by
    rw [statRemovalMatches,evaluate,vectorTwo]
    change evaluate (NumberedWindowInternalCoverCartesianFoldTargets.flatMap (statRemovalBlock p))
      (numbersNumber removed ::ᵥ a ::ᵥ nil) = _
    exact exact_CartesianFoldValue (statRemovalBlock p)
      (fun raw (param : List.Vector Nat 1) => successes p (param.get 0) raw)
      (blockValue p) removed (a ::ᵥ nil)
  change evaluate (someStatRemoved p) xs = _
  rw [someStatRemoved,evaluate,vectorTwo]
  change evaluate ID1Completion.InternalLessThan.ltTest
    (0 ::ᵥ evaluate (statRemovalMatches p) xs ::ᵥ nil) = _
  rw [found,exactLessThanEvaluation]
  let ok := removed.any (fun r => evaluate p (r ::ᵥ a ::ᵥ nil) == 1)
  change (if 0 < numbersNumber (removed.flatMap (successes p a)) then 1 else 0) = ok.toNat
  by_cases called : ok = true
  · simp only [if_pos ((nonempty p a removed).2 called),called,Bool.toNat_true]
  · have fails : ¬ 0 < numbersNumber (removed.flatMap (successes p a)) :=
      fun h => called ((nonempty p a removed).1 h)
    have absent : ok = false := Bool.eq_false_of_not_eq_true called
    simp only [if_neg fails,absent,Bool.toNat_false]

theorem exact_StatRemovalScanNumeric : StatRemovalScanNumeric := by
  intro p added removed
  rw [allStatRemoved,exact_NumericCopyGuard]
  have point (a : Nat) :
      (evaluate (someStatRemoved p) (a ::ᵥ numbersNumber removed ::ᵥ nil) == 1) =
        removed.any (fun r => evaluate p (r ::ᵥ a ::ᵥ nil) == 1) := by
    rw [someValue]
    cases removed.any (fun r => evaluate p (r ::ᵥ a ::ᵥ nil) == 1) <;> rfl
  simp only [point]

#print axioms exact_StatRemovalScanNumeric

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanNumericProofV1
