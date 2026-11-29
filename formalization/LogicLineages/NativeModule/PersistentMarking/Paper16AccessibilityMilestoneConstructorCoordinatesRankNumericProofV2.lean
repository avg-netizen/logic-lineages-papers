module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRankNumericTargetsV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowAdmissionChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticCopyChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowHeadEnumerationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! Numeric interpretation of the exact checked constructor rank AST. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRankNumericProofV2

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch)
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (vectorTwo exactEqualityEvaluation)
open NumberedWindowAdmissionChecks (exact_WindowConstants)
open NumberedWindowAdmissionTargets (window)
open NumberedWindowArithmeticCopyChecks (exact_ExactClassRank)
open NumberedWindowArithmeticHeadCode (encodeHead)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowCopyAlgorithm (rank)
open NumberedWindowHeadEnumerationProof (bit)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparsePathEnvelope (run)
open Paper16AccessibilityMilestoneConstructorCoordinatesRankNumericTargetsV2
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1

private theorem queryRank (code x : Nat) :
    run (rankQuery code) x = if run headCode x = code then 1 else 0 := by
  unfold rankQuery run
  rw [evaluate,vectorTwo]
  change evaluate equalityTest (evaluate headCode (x ::ᵥ nil) ::ᵥ
    evaluate (literal 1 code) (x ::ᵥ nil) ::ᵥ nil) = _
  rw [literalEvaluation,exactEqualityEvaluation]

private theorem dispatchFromTable (rows : List (Nat × Nat)) (x n : Nat)
    (hit : (run headCode x,n) ∈ rows)
    (consistent : ∀ p ∈ rows, p.1 = run headCode x → p.2 = n) :
    run (rankDispatch rows) x = n := by
  induction rows with
  | nil => cases hit
  | cons p tail ih =>
    obtain ⟨code,k⟩ := p
    change run (branch (rankQuery code) (rankDispatch tail) (literal 1 k)) x = n
    have branchValue := evalBranch (rankQuery code) (rankDispatch tail) (literal 1 k) (x ::ᵥ nil)
    change run (branch (rankQuery code) (rankDispatch tail) (literal 1 k)) x =
      (if run (rankQuery code) x = 0 then run (rankDispatch tail) x else run (literal 1 k) x)
      at branchValue
    rw [branchValue,queryRank]
    by_cases e : run headCode x = code
    · have rankEq := consistent (code,k) List.mem_cons_self e.symm
      rw [if_pos e,if_neg Nat.one_ne_zero]
      change evaluate (literal 1 k) (x ::ᵥ nil) = n
      rw [literalEvaluation]
      exact rankEq
    · have found : (run headCode x,n) ∈ tail := by
        rcases List.mem_cons.mp hit with same | mem
        · exact (e (congrArg Prod.fst same)).elim
        · exact mem
      have done := ih found (fun p hp => consistent p (List.mem_cons_of_mem _ hp))
      rw [if_neg e,if_pos rfl]
      exact done

theorem exact_PackedHeadRank : PackedHeadRank := by
  intro S K f x allowed read
  obtain ⟨r,rankF⟩ := allowed.1
  have actual : rank S.entries (encodeHead f) = some r := by
    rw [exact_ExactClassRank S f,rankF]
  have member : encodeHead f ∈ (fixed S K).window.2 := by
    rw [← List.contains_iff_mem]
    change (window S K).2.contains (encodeHead f) = true
    rw [exact_WindowConstants.2]
    exact (bit S K f).mpr allowed
  rw [rankF]
  change run (rankDispatch (rankTable S K)) x = r
  apply dispatchFromTable
  · rw [read]
    exact List.mem_filterMap.mpr ⟨encodeHead f,member,by simp [actual]⟩
  · intro p hp sameCode
    obtain ⟨v,_,generated⟩ := List.mem_filterMap.mp hp
    have same : v = p.1 := by
      cases hr : rank S.entries v with
      | none => simp [hr] at generated
      | some k =>
        have pair : (v,k) = p := by simpa only [hr,Option.map_some,Option.some.injEq] using generated
        exact congrArg Prod.fst pair
    rw [same,sameCode,read,actual] at generated
    have pair := Option.some.inj generated
    exact (congrArg Prod.snd pair).symm

#print axioms exact_PackedHeadRank

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRankNumericProofV2
