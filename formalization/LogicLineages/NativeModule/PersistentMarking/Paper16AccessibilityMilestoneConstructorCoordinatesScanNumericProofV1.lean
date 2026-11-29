module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanNumericTargetsV1
import LogicLineages.ComputabilityKnowledge.GorbowPRProgramProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonLambdaRowsNumericProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open InternalEqualityTest (predecessor)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorOne vectorThree)
open NumberedWindowInternalLiteralSingletonLambdaRowsNumericProof (evalPredecessor)
open NumberedWindowInternalSparsePathEnvelope (run)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesScanNumericTargetsV1

private theorem scanNext (d : Program 3) (f s t : Nat) :
    evaluate (scanWitness d) ((f+1) ::ᵥ s ::ᵥ t ::ᵥ nil) =
    if evaluate d (s ::ᵥ f ::ᵥ t ::ᵥ nil) = 1 then f+1
    else evaluate (scanWitness d) (f ::ᵥ s ::ᵥ t ::ᵥ nil) := by
  let prior := evaluate (scanWitness d) (f ::ᵥ s ::ᵥ t ::ᵥ nil)
  let tape := f ::ᵥ prior ::ᵥ s ::ᵥ t ::ᵥ nil
  let atCurrent : Program 4 := .composition d ![.projection 2,.projection 0,.projection 3]
  have current : evaluate atCurrent tape = evaluate d (s ::ᵥ f ::ᵥ t ::ᵥ nil) := by
    unfold atCurrent
    rw [evaluate,vectorThree] <;> rfl
  have next : evaluate (.composition .succ (fun _ : Fin 1 => .projection 0)) tape = f+1 := by
    rw [evaluate,vectorOne] <;> rfl
  have previous : evaluate (.projection 1) tape = prior := rfl
  rw [scanWitness,Proof.recursionSuccessor]
  change evaluate (InternalAcceptance.branch (GorbowVerifierNormalization.normalize atCurrent)
    (.projection 1) (.composition .succ (fun _ : Fin 1 => .projection 0))) tape = _
  rw [evalBranch,evalNormalize,current,previous,next]
  by_cases h : evaluate d (s ::ᵥ f ::ᵥ t ::ᵥ nil) = 1 <;> simp [h,prior] <;> rfl

theorem exact_ScanSelected : ScanSelected := by
  intro d fuel s t witness within accepted
  induction fuel with
  | zero => omega
  | succ n ih =>
    rw [scanNext]
    by_cases newest : evaluate d (s ::ᵥ n ::ᵥ t ::ᵥ nil) = 1
    · exact ⟨n,if_pos newest,newest⟩
    · have earlier : witness < n := by
        have different : witness ≠ n := fun eq => newest (eq ▸ accepted)
        omega
      obtain ⟨chosen,record,checked⟩ := ih earlier
      exact ⟨chosen,(if_neg newest).trans record,checked⟩

private theorem endpointValue (p : Program 1) (y x : Nat) (j : Fin 2) :
    evaluate (atEndpoint p j) (y ::ᵥ x ::ᵥ nil) = run p ((y ::ᵥ x ::ᵥ nil).get j) := by
  rw [atEndpoint,evaluate,vectorOne] <;> rfl

theorem exact_NumericMultisetEarlier : NumericMultisetEarlier := by
  intro d bag fuel y x witness within accepted
  let tape := y ::ᵥ x ::ᵥ nil
  let selected : Program 2 :=
    .composition (scanWitness d) ![fuel,atEndpoint bag 1,atEndpoint bag 0]
  have source : evaluate (atEndpoint bag 1) tape = run bag x := endpointValue bag y x 1
  have target : evaluate (atEndpoint bag 0) tape = run bag y := endpointValue bag y x 0
  obtain ⟨chosen,record,checked⟩ := exact_ScanSelected d (evaluate fuel tape) (run bag x) (run bag y)
    witness within accepted
  have f : evaluate selected tape = chosen+1 := by
    unfold selected
    rw [evaluate,vectorThree]
    change evaluate (scanWitness d)
      (evaluate fuel tape ::ᵥ evaluate (atEndpoint bag 1) tape ::ᵥ evaluate (atEndpoint bag 0) tape ::ᵥ nil) = _
    rw [source,target]
    exact record
  have w : evaluate (chosenWitness d bag fuel) tape = chosen := by
    rw [chosenWitness,evaluate,vectorOne]
    change evaluate predecessor (evaluate selected tape ::ᵥ nil) = chosen
    rw [f,evalPredecessor] <;> rfl
  rw [multisetEarlier,evaluate,vectorThree]
  change evaluate d (evaluate (atEndpoint bag 1) tape ::ᵥ evaluate (chosenWitness d bag fuel) tape ::ᵥ
    evaluate (atEndpoint bag 0) tape ::ᵥ nil) = 1
  rw [source,w,target]
  exact checked

#print axioms exact_ScanSelected
#print axioms exact_NumericMultisetEarlier

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScanNumericProofV1
