module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.ComputabilityKnowledge.GorbowPRProgramStatementChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecEvaluationProof

/-! Frozen target SHA-256 112acc69e97db9877876d007bd3dba4bce90d557c18bb1057e59a6ddb418a68d. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelNumericProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open GorbowPRProgram.StatementChecks (recursionSuccessor)
open InternalAcceptance (conjunction)
open InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactEqualityEvaluation)
open InternalListCodec (consCode headCode tailCode)
open InternalListCodecEvaluationProof (consEvaluation headEvaluation tailEvaluation)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowFieldAlgorithm (packNode unpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparsePathEnvelope (field run)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowStatAlgorithm (peelStep peelParts peel)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (atEndpoint)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statEndpointEqual statMatchingLambda)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1

private theorem binaryEval {n : Nat} (p : Program 2) (q r : Program n) (v : List.Vector Nat n) :
    evaluate (.composition p ![q,r]) v = evaluate p (evaluate q v ::ᵥ evaluate r v ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem endpoint (p : Program 1) (i : Fin 2) (v : List.Vector Nat 2) :
    evaluate (atEndpoint p i) v = run p (v.get i) := by
  rw [atEndpoint,evaluate,vectorOne] <;> rfl

private theorem bothOne {n : Nat} (p q : Program n) (v : List.Vector Nat n) :
    evaluate (conjunction p q) v = 1 ↔ evaluate p v = 1 ∧ evaluate q v = 1 := by
  rw [conjunctionEvaluation]
  split <;> simp_all

private theorem headerTwo (u : Nat) :
    run (header 2 2) u = 1 ↔ ∃ d a, unpackNode u = some (2,[d,a]) := by
  rw [show header 2 2 = NumberedWindowInternalSparsePathEnvelope.nodeGood (literal 1 2) 2 from rfl,
    nodeArity _ _ _ 2 (literalEvaluation 1 2 (u ::ᵥ nil))]
  constructor
  · rintro ⟨fields,raw,count⟩
    rcases fields with _ | ⟨d,_ | ⟨a,_ | ⟨excess,rest⟩⟩⟩ <;> simp at count
    exact ⟨d,a,raw⟩
  · rintro ⟨d,a,raw⟩
    exact ⟨[d,a],raw,rfl⟩

private theorem sameBinder (q r : Nat) :
    evaluate statMatchingLambda (q ::ᵥ r ::ᵥ nil) = 1 ↔
      ∃ d a b, unpackNode q = some (2,[d,a]) ∧ unpackNode r = some (2,[d,b]) := by
  have showEq (d e a b : Nat) :
      evaluate (statEndpointEqual 0 0) (packNode 2 [d,a] ::ᵥ packNode 2 [e,b] ::ᵥ nil) = 1 ↔ d = e := by
    rw [statEndpointEqual,binaryEval,endpoint,endpoint]
    change evaluate equalityTest
      (run (field 0) (packNode 2 [d,a]) ::ᵥ run (field 0) (packNode 2 [e,b]) ::ᵥ nil) = 1 ↔ _
    rw [fieldPacked,fieldPacked]
    change evaluate equalityTest (d ::ᵥ e ::ᵥ nil) = 1 ↔ _
    rw [exactEqualityEvaluation]
    split <;> simp_all
  simp only [statMatchingLambda,bothOne,endpoint]
  change run (header 2 2) q = 1 ∧ run (header 2 2) r = 1 ∧ _ ↔ _
  rw [headerTwo,headerTwo]
  constructor
  · rintro ⟨⟨d,a,left⟩,⟨e,b,right⟩,checked⟩
    rw [codeOfNode left,codeOfNode right] at checked
    have eq := (showEq d e a b).1 checked
    exact ⟨d,a,b,left,eq.symm ▸ right⟩
  · rintro ⟨d,a,b,left,right⟩
    refine ⟨⟨d,a,left⟩,⟨d,b,right⟩,?_⟩
    rw [codeOfNode left,codeOfNode right]
    exact (showEq d d a b).2 rfl

private theorem onPair (p : Program 2) (q r : Nat) :
    evaluate (onStatPair p) ((1 + Nat.pair q r) ::ᵥ nil) = evaluate p (q ::ᵥ r ::ᵥ nil) := by
  rw [onStatPair,binaryEval,headEvaluation,tailEvaluation]
  simp

private theorem noPeel (q r : Nat)
    (no : ¬ ∃ d a b, unpackNode q = some (2,[d,a]) ∧ unpackNode r = some (2,[d,b])) :
    peelStep (q,r) = (q,r) := by
  unfold peelStep
  cases hq : unpackNode q with
  | none => simp [hq]
  | some left =>
    cases hr : unpackNode r with
    | none => simp [hq,hr]
    | some right =>
      simp only [Prod.fst,Prod.snd,hq,hr,Option.bind_eq_bind,Option.bind_some]
      unfold peelParts
      split
      · rename_i oldLeft oldRight s a t b
        by_cases h : s = t
        · subst t
          exact (no ⟨s,a,b,hq,hr⟩).elim
        · simp [h]
      · rfl

set_option maxHeartbeats 570000 in
theorem exact_StatPeelStepNumeric : StatPeelStepNumeric := by
  intro q r
  rw [statPeelStateStep,evalBranch,evalNormalize,onPair]
  by_cases matchLam : evaluate statMatchingLambda (q ::ᵥ r ::ᵥ nil) = 1
  · obtain ⟨d,a,b,left,right⟩ := (sameBinder q r).1 matchLam
    simp only [matchLam,if_true,Nat.one_ne_zero,if_false]
    rw [onPair]
    have step : peelStep (q,r) = (a,b) := by
      simp [peelStep,left,right,peelParts,Option.bind_eq_bind]
    rw [step,statPeeledChildren,binaryEval,endpoint,endpoint]
    change evaluate consCode (run (field 1) q ::ᵥ run (field 1) r ::ᵥ nil) = _
    rw [codeOfNode left,codeOfNode right,fieldPacked,fieldPacked]
    exact consEvaluation a b
  · rw [noPeel q r (fun h => matchLam ((sameBinder q r).2 h))]
    simp only [matchLam,if_false,if_true]
    rfl

private theorem peelAt (n q r : Nat) :
    evaluate statPeelIterate (n ::ᵥ (1 + Nat.pair q r) ::ᵥ nil) =
      1 + Nat.pair (peel n (q,r)).1 (peel n (q,r)).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold statPeelIterate
    rw [recursionSuccessor]
    change evaluate statPeelStateStep
      (evaluate statPeelIterate (n ::ᵥ (1 + Nat.pair q r) ::ᵥ nil) ::ᵥ nil) = _
    rw [ih]
    exact exact_StatPeelStepNumeric (peel n (q,r)).1 (peel n (q,r)).2

theorem exact_StatPeelPairNumeric : StatPeelPairNumeric := by
  intro q r
  rw [statPeelPair,binaryEval,consEvaluation]
  exact peelAt q q r

#print axioms exact_StatPeelStepNumeric
#print axioms exact_StatPeelPairNumeric

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelNumericProofV1
