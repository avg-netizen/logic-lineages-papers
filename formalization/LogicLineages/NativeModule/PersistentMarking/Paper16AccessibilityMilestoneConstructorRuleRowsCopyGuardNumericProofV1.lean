module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverCartesianFoldNumericThinProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardNumericProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowPRInternalControl List.Vector
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne vectorTwo zeroTestEvaluation)
open ID1Completion.InternalListCodecEvaluationProof (consEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowInternalCoverCartesianFoldNumericThinProof (exact_CartesianFoldValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1

private def failures (p : Program 2) (x a : Nat) : List Nat :=
  if evaluate p (a ::ᵥ x ::ᵥ nil) = 1 then [] else [0]

private theorem failedValue (p : Program 2) (a : Nat) (params : List.Vector Nat 1) :
    evaluate (failedCopyAt p) (a ::ᵥ params) =
      numbersNumber (failures p (params.get 0) a) := by
  have tape : params = params.get 0 ::ᵥ nil := by
    apply List.Vector.ext
    intro i
    obtain rfl := Fin.eq_zero i
    rfl
  rw [tape]
  change evaluate (failedCopyAt p) (a ::ᵥ params.get 0 ::ᵥ nil) =
    numbersNumber (failures p (params.get 0) a)
  rw [failedCopyAt,evalBranch,evalNormalize]
  by_cases accepted : evaluate p (a ::ᵥ params.get 0 ::ᵥ nil) = 1
  · simp only [accepted,if_true,Nat.one_ne_zero,if_false,failures,numbersNumber] <;> rfl
  · simp only [accepted,ite_false,ite_true,failures]
    rw [failedCopy,evaluate,vectorTwo]
    change evaluate ID1Completion.InternalListCodec.consCode (0 ::ᵥ 0 ::ᵥ nil) = _
    rw [consEvaluation] <;> rfl

private theorem allEmpty (p : Program 2) (x : Nat) (xs : List Nat) :
    numbersNumber (xs.flatMap (failures p x)) = 0 ↔
      xs.all (fun a => evaluate p (a ::ᵥ x ::ᵥ nil) == 1) = true := by
  induction xs with
  | nil => simp [numbersNumber]
  | cons a tail ih =>
    by_cases passed : evaluate p (a ::ᵥ x ::ᵥ nil) = 1
    · simpa [List.flatMap_cons,failures,passed] using ih
    · simp [List.flatMap_cons,failures,passed,numbersNumber]

theorem exact_NumericCopyGuard : NumericCopyGuard := by
  intro p copies x
  unfold allCopyRelations
  rw [evaluate,vectorOne,zeroTestEvaluation]
  let F := fun a (ps : List.Vector Nat 1) => failures p (ps.get 0) a
  rw [exact_CartesianFoldValue (failedCopyAt p) F (failedValue p) copies (x ::ᵥ nil)]
  change (if numbersNumber (copies.flatMap (failures p x)) = 0 then 1 else 0) = _
  let expected := copies.all (fun a => evaluate p (a ::ᵥ x ::ᵥ nil) == 1)
  change (if numbersNumber (copies.flatMap (failures p x)) = 0 then 1 else 0) = expected.toNat
  have iff := allEmpty p x copies
  cases h : expected with
  | true =>
    have empty := iff.mpr h
    simp [empty]
  | false =>
    have some : numbersNumber (copies.flatMap (failures p x)) ≠ 0 := by
      intro empty
      have yes : expected = true := iff.mp empty
      rw [h] at yes
      cases yes
    simp [some]

#print axioms exact_NumericCopyGuard

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardNumericProofV1
