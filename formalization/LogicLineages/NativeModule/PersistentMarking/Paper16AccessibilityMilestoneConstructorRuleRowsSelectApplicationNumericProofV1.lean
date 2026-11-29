module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectApplicationNumericTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseApplicationFrontendNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectApplicationNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch actualConjunctionEvaluation)
open NumberedWindowAddressApplication (application graph)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorOne vectorTwo vectorThree)
open NumberedWindowInternalSparseApplicationFrontend (applicationGuard)
open NumberedWindowInternalSparseApplicationFrontendTargets (ActualScalarCalibration)
open NumberedWindowInternalSparseApplicationFrontendNumericChecks (exact_AllInputGuardedApplication)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowScalarAlgorithm (Settings)
open Paper16AccessibilityMilestoneOptionApplicationV2
  (candidateAddress optionApplicationOf exact_OptionApplicationOfCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectChainTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectApplicationNumericTargetsV1

theorem exact_SelectCandidateAtApplication (s : Settings) (i : Program 1) (L : Program 3)
    (iFit : ActualScalarCalibration s i) (lFit : ActualLeastCalibration s L) (a b target : Nat)
    (good : application s a b = some target) :
    evaluate (candidateAddress L) (a ::ᵥ b ::ᵥ nil) = target := by
  let xs := a ::ᵥ b ::ᵥ nil
  let p := candidateAddress L
  let h : Program 2 := Program.composition (applicationGuard i L) ![.projection 0,.projection 1,p]
  have value := exact_OptionApplicationOfCalibration s i L iFit lFit a b
  rw [good] at value
  change evaluate (branch h (constantZero 2) (.composition .succ (fun _ : Fin 1 => p))) xs =
    Encodable.encode (some target) at value
  rw [evalBranch] at value
  have zero : evaluate (constantZero 2) xs = 0 := rfl
  have emitted : evaluate (.composition .succ (fun _ : Fin 1 => p)) xs = evaluate p xs + 1 := by
    rw [evaluate,vectorOne] <;> rfl
  rw [zero,emitted] at value
  change (if evaluate h xs = 0 then 0 else evaluate p xs + 1) = target+1 at value
  split at value
  · cases value
  · exact Nat.succ.inj value

theorem exact_SelectApplicationNumeric : SelectApplicationNumeric := by
  intro s i L xs fn args result iFit lFit succeeds
  induction args generalizing fn with
  | nil =>
    change some (evaluate fn xs) = some result at succeeds
    exact ⟨rfl,Option.some.inj succeeds⟩
  | cons pair rest ih =>
    obtain ⟨σ,arg⟩ := pair
    let a := evaluate fn xs
    let b := evaluate arg xs
    let next := selectApply L fn arg
    change (application s a b).bind
      (fun y => addressedApplications s y (rest.map (fun p => evaluate p.2 xs))) = some result at succeeds
    cases hApp : application s a b with
    | none => rw [hApp] at succeeds; cases succeeds
    | some target =>
      have chosen := exact_SelectCandidateAtApplication s i L iFit lFit a b target hApp
      have nextValue : evaluate next xs = target := by
        change evaluate (selectApply L fn arg) xs = target
        rw [selectApply,evaluate,vectorTwo]
        exact chosen
      have check : evaluate (checkSelectApply i L fn arg) xs = 1 := by
        rw [checkSelectApply,evaluate,vectorThree]
        change evaluate (applicationGuard i L) (a ::ᵥ b ::ᵥ evaluate next xs ::ᵥ nil) = 1
        rw [nextValue,exact_AllInputGuardedApplication s i L iFit lFit,graph,hApp]
        simp
      have tail : addressedApplications s (evaluate next xs) (rest.map (fun p => evaluate p.2 xs)) = some result := by
        rw [nextValue]
        rw [hApp] at succeeds
        exact succeeds
      obtain ⟨passed,selected⟩ := ih next tail
      constructor
      · rw [selectRun,actualConjunctionEvaluation,check,passed] <;> rfl
      · exact selected

#print axioms exact_SelectCandidateAtApplication
#print axioms exact_SelectApplicationNumeric

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectApplicationNumericProofV1
