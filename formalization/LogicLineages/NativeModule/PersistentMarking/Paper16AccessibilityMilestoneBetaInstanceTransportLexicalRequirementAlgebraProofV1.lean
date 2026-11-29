module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeFitProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPairingEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open InternalEqualityTest (predecessor equalityTest)
open InternalEqualityTestEvaluationProof (exactPredecessorEvaluation exactEqualityEvaluation)
open InternalPairingEvaluationProof (exactPairingEvaluation)
open InternalListCodecEvaluationProof (consEvaluation)
open InternalApplicationCertificateConstructors (pairOf)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorOne vectorTwo vectorThree)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ScratchAppendOnLists)
open NumberedWindowLexicalAlgorithm (Requirement restrict slot join binder discharge)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeTargetsV1 (requirementDischarge)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalDischargeFitProofV1 (exact_PhysicalLexicalDischargeFit)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRawRequirementsTargetsV1

theorem exact_LexicalComposeTwo {arity : Nat} (P : Program 2) (L R : Program arity)
    (xs : List.Vector Nat arity) :
    evaluate (.composition P ![L,R]) xs = evaluate P (evaluate L xs ::ᵥ evaluate R xs ::ᵥ nil) := by
  rw [evaluate,vectorTwo]
  rfl

theorem exact_LexicalComposeThree {arity : Nat} (P : Program 3) (L M R : Program arity)
    (xs : List.Vector Nat arity) :
    evaluate (.composition P ![L,M,R]) xs =
      evaluate P (evaluate L xs ::ᵥ evaluate M xs ::ᵥ evaluate R xs ::ᵥ nil) := by
  rw [evaluate,vectorThree]
  rfl

theorem exact_LexicalAfter {arity : Nat} (P : Program 1) (L : Program arity)
    (xs : List.Vector Nat arity) :
    evaluate (after P L) xs = evaluate P (evaluate L xs ::ᵥ nil) := by
  rw [after,evaluate,vectorOne]

theorem exact_LexicalRestrict {arity : Nat} (P R : Program arity) (xs : List.Vector Nat arity)
    (ok : Bool) (need : Requirement)
    (flag : evaluate P xs = ok.toNat)
    (value : evaluate R xs = positiveRequirementCode need) :
    evaluate (requireFlag P R) xs = positiveRequirementCode (restrict ok need) := by
  rw [requireFlag,evalBranch,evalNormalize,flag,value]
  cases ok <;> simp [restrict,positiveRequirementCode] <;> rfl

theorem exact_LexicalCompare {arity : Nat} (L R : Program arity) (xs : List.Vector Nat arity) :
    evaluate (eqRequirements L R) xs = (evaluate L xs == evaluate R xs).toNat := by
  rw [eqRequirements,exact_LexicalComposeTwo,exactEqualityEvaluation]
  by_cases h : evaluate L xs = evaluate R xs
  · rw [if_pos h,beq_iff_eq.mpr h] <;> rfl
  · have unequal : (evaluate L xs == evaluate R xs) = false :=
      Bool.eq_false_iff.mpr (fun yes => h (beq_iff_eq.mp yes))
    rw [if_neg h,unequal] <;> rfl

theorem exact_LexicalSingleton (index ty : Nat) :
    evaluate singletonRequirement (index ::ᵥ ty ::ᵥ nil) =
      positiveRequirementCode (slot index ty) := by
  rw [singletonRequirement,exact_LexicalAfter,exact_LexicalComposeTwo,pairOf,exact_LexicalComposeTwo]
  change (evaluate InternalListCodec.consCode
    (evaluate InternalPairing.pairing (index ::ᵥ ty ::ᵥ nil) ::ᵥ 0 ::ᵥ nil)) + 1 = _
  rw [exactPairingEvaluation,consEvaluation]
  rfl

private theorem appendCode (left right : List (Nat × Nat)) :
    evaluate InternalApplicationValidityStackAppend.append
      (requirementCode left ::ᵥ requirementCode right ::ᵥ nil) = requirementCode (left ++ right) := by
  unfold requirementCode
  rw [List.map_append]
  exact exact_ScratchAppendOnLists _ _

theorem exact_LexicalJoin (left right : Requirement) :
    evaluate joinRequirements
      (positiveRequirementCode left ::ᵥ positiveRequirementCode right ::ᵥ nil) =
    positiveRequirementCode (join left right) := by
  rcases left with ⟨valid₀,left⟩
  rcases right with ⟨valid₁,right⟩
  cases valid₀
  · rw [joinRequirements,evalBranch]
    rfl
  cases valid₁
  · rw [joinRequirements,evalBranch]
    change (if requirementCode left + 1 = 0 then 0 else _) = 0
    rw [if_neg (Nat.succ_ne_zero _),evalBranch]
    rfl
  rw [joinRequirements,evalBranch]
  change (if requirementCode left + 1 = 0 then 0 else _) = _
  rw [if_neg (Nat.succ_ne_zero _),evalBranch]
  change (if requirementCode right + 1 = 0 then 0 else _) = _
  rw [if_neg (Nat.succ_ne_zero _)]
  simp only [exact_LexicalAfter,exact_LexicalComposeTwo,needPredecessor]
  change (evaluate InternalApplicationValidityStackAppend.append
    (evaluate predecessor ((requirementCode left+1) ::ᵥ nil) ::ᵥ
     evaluate predecessor ((requirementCode right+1) ::ᵥ nil) ::ᵥ nil)) + 1 =
      requirementCode (left ++ right) + 1
  rw [exactPredecessorEvaluation,exactPredecessorEvaluation]
  change evaluate InternalApplicationValidityStackAppend.append
    (requirementCode left ::ᵥ requirementCode right ::ᵥ nil) + 1 = requirementCode (left ++ right) + 1
  rw [appendCode]

theorem exact_LexicalBinder (dom : Nat) (need : Requirement) :
    evaluate dischargeRequirements (positiveRequirementCode need ::ᵥ dom ::ᵥ nil) =
      positiveRequirementCode (binder dom need) := by
  rcases need with ⟨valid,need⟩
  cases valid
  · rw [dischargeRequirements,evalBranch]
    cases h : (discharge dom need).1 <;> rfl
  rw [dischargeRequirements,evalBranch]
  change (if requirementCode need+1 = 0 then 0 else _) = _
  rw [if_neg (Nat.succ_ne_zero _),exact_LexicalComposeTwo,needPredecessor,exact_LexicalAfter]
  change evaluate requirementDischarge
    (evaluate predecessor ((requirementCode need+1) ::ᵥ nil) ::ᵥ dom ::ᵥ nil) = _
  rw [exactPredecessorEvaluation]
  change evaluate requirementDischarge (requirementCode need ::ᵥ dom ::ᵥ nil) =
    positiveRequirementCode (restrict true (discharge dom need))
  rw [exact_PhysicalLexicalDischargeFit]
  rcases discharge dom need with ⟨valid,remain⟩
  cases valid <;> rfl

#print axioms exact_LexicalComposeTwo
#print axioms exact_LexicalComposeThree
#print axioms exact_LexicalAfter
#print axioms exact_LexicalRestrict
#print axioms exact_LexicalCompare
#print axioms exact_LexicalSingleton
#print axioms exact_LexicalJoin
#print axioms exact_LexicalBinder

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementAlgebraProofV1
