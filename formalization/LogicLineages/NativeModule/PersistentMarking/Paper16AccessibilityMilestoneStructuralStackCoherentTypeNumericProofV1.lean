module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! The final type guard explicitly checks the original finite admitted type list.
Frozen target SHA-256 `14dc6d6da69c980c5fdf73016a8331d634d1c85e3d0bb1251b6894b4c3122b98`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentTypeNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorTwo)
open NumberedWindowAddressAlgorithm (typeBit)
open NumberedWindowInternalAuxWindowMemoTargets (typeGuard)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open Paper16AccessibilityMilestoneStructuralStackAdmissionTargetsV3 (literalMember)
open Paper16AccessibilityMilestoneStructuralStackCoherentWindowTargetsV3

private theorem memValue (codes : List Nat) (k : Nat) :
    run (literalMember codes) k = (codes.contains k).toNat := by
  have code (xs : List Nat) : Encodable.encode xs = numbersNumber xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Encodable.encode_list_cons,Encodable.encode_nat,ih,numbersNumber,Nat.add_comm 1] <;> rfl
  unfold run literalMember
  rw [evaluate,vectorTwo]
  change evaluate scratchMember
    (evaluate (literal 1 (Encodable.encode codes)) (k ::ᵥ nil) ::ᵥ k ::ᵥ nil) = _
  rw [literalEvaluation,exact_AllInputScratchMembership,code,numbersRoundTrip]
  change (codes.any (fun x => x == k)).toNat = _
  congr 1
  induction codes with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons,List.contains_cons,ih]
    have sym : (a == k) = (k == a) := by
      by_cases same : a = k
      · subst a
        rfl
      · simp [beq_iff_eq,same,Ne.symm same]
    rw [sym]

theorem exact_FiniteTypeProgramFit : FiniteTypeProgramFit := by
  intro s TV fit ty
  change evaluate (finiteTypeProgram s TV) (ty ::ᵥ nil) = (typeGuard s ty).toNat
  have check := (show evaluate (literalMember s.window.1) (ty ::ᵥ nil) = _ from memValue s.window.1 ty)
  rw [finiteTypeProgram,conjunctionEvaluation,fit ty,check,typeGuard]
  cases typeBit ty <;> cases s.window.1.contains ty <;> rfl

#print axioms exact_FiniteTypeProgramFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCoherentTypeNumericProofV1
