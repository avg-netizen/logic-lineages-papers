module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

/-! Numeric preservation of the original bottom leaf; object introductions
and installation are separate obligations. Frozen target9c690e39684bff77f48e9b828062603ceb49faf96679961d84008727e9738a60. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontNumericProofV1
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open NumberedWindowInternalFreshProbeDispatchProgram (literal zeroAt compareNumbers)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof
  (compositeTwo compareEvaluation zeroEvaluation literalEvaluation)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (atSlot tape)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowInternalLiteralRootDispatchNumericProof (exact_LiteralRootGuard guard)
open NumberedWindowAnnotationAlgorithm (annotations)
open NumberedWindowFieldAlgorithm (packNode pack unpackNode)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open NumberedWindowRootDispatchAlgorithm (parts fixed)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneCommonTupleBottomFrontTargetsV3

private theorem consOut {n : Nat} (p q : Program n) (xs : List.Vector Nat n) :
    evaluate (consOf p q) xs = pair (evaluate p xs) (evaluate q xs) + 1 := by
  rw [consOf,compositeTwo]
  exact consValue _ _

private theorem outputValue (Ann : Program 1) (fit : AnnotationTypeFit Ann) (q w r : Nat) :
    evaluate (bottomOutput Ann) (tape q w r) = packNode 3 [(annotations q).1] := by
  simp only [bottomOutput,consOut,literalEvaluation,zeroEvaluation,atSlot]
  change pair 3 (pair (evaluate Ann (q ::ᵥ nil)) 0 + 1) + 1 = _
  rw [fit]
  rfl

private theorem differentValue (q w r : Nat) :
    evaluate bottomDifferent (tape q w r) = if q = r then 0 else 1 := by
  rw [bottomDifferent,evalBranch]
  have e : evaluate (.composition compareNumbers ![.projection 0,.projection 2]) (tape q w r) =
      if q = r then 1 else 0 := by
    change evaluate (.composition compareNumbers (Fin.cons (.projection 0) (Fin.cons (.projection 2) Fin.elim0))) (tape q w r) = _
    rw [compositeTwo]
    exact compareEvaluation q r
  rw [e]
  by_cases same : q = r <;> simp [same,literalEvaluation,InternalAcceptance.constantZero,evaluate]

private def both (a b : Nat) : Nat := if a = 1 ∧ b = 1 then 1 else 0

private theorem bneValue (q r : Nat) : (q != r) = if q = r then false else true := by
  by_cases h : q = r
  · subst r
    simp
  · rw [if_neg h]
    exact bne_iff_ne.mpr h

private theorem beqValue (q r : Nat) : (q == r) = if q = r then true else false := by
  by_cases h : q = r
  · subst r
    simp
  · rw [if_neg h]
    exact Bool.eq_false_iff.mpr (fun yes => h (beq_iff_eq.mp yes))

private theorem booleanKernel (a b : Bool) (q r t : Nat) :
    both 1 (both a.toNat (both b.toNat (both (if q = r then 0 else 1) (if r = t then 1 else 0)))) =
      (a && b && (q != t && t == r)).toNat := by
  rw [bneValue,beqValue]
  cases a <;> cases b <;> by_cases p : q = r <;> by_cases w : r = t <;> by_cases k : q = t <;>
    simp_all [both,Bool.toNat,eq_comm]

private theorem checkLeaf (V Ann : Program 1) (syntaxFit : ActualRawSyntax V)
    (annFit : AnnotationTypeFit Ann) (entries : NumberedWindowCopyAlgorithm.Entries) (heads : List Nat)
    (q cert r : Nat) (fs : List Nat)
    (decoded : unpackNode cert = some (7,fs)) :
    evaluate (bottomLeaf V Ann) (tape q cert r) = (parts (fixed entries heads) q r 7 fs).toNat := by
  let xs := tape q cert r
  have source : evaluate (onRaw V 0) xs = (syntaxBits q).1.toNat := by
    rw [atSlot]
    exact syntaxFit q
  have target : evaluate (onRaw V 2) xs = (syntaxBits r).1.toNat := by
    rw [atSlot]
    exact syntaxFit r
  have proposed : evaluate (.composition compareNumbers ![.projection 2,bottomOutput Ann]) xs =
      if r = packNode 3 [(annotations q).1] then 1 else 0 := by
    change evaluate (.composition compareNumbers (Fin.cons (.projection 2) (Fin.cons (bottomOutput Ann) Fin.elim0))) xs = _
    rw [compositeTwo]
    change evaluate compareNumbers (r ::ᵥ evaluate (bottomOutput Ann) xs ::ᵥ nil) = _
    rw [outputValue Ann annFit q cert r]
    exact compareEvaluation _ _
  change evaluate (bottomLeaf V Ann) xs = _
  cases fs with
  | nil =>
    have gate := (exact_LiteralRootGuard 7 0 q cert r).2 ⟨[],decoded,rfl⟩
    change evaluate (guard 7 0) xs = 1 at gate
    have diff := differentValue q cert r
    change evaluate bottomDifferent xs = _ at diff
    change evaluate (bottomLeaf V Ann) xs =
      ((syntaxBits q).1 && (syntaxBits r).1 &&
        (q != packNode 3 [(annotations q).1] && packNode 3 [(annotations q).1] == r)).toNat
    simp only [bottomLeaf,conjunctionEvaluation,gate,source,target,proposed,diff]
    convert booleanKernel (syntaxBits q).1 (syntaxBits r).1 q r (packNode 3 [(annotations q).1]) using 1 <;> simp [both]
  | cons f fs =>
    have gate : evaluate (guard 7 0) xs ≠ 1 := by
      intro yes
      obtain ⟨other,otherDecoded,len⟩ := (exact_LiteralRootGuard 7 0 q cert r).1 yes
      rw [decoded] at otherDecoded
      have equal := (Prod.mk.inj (Option.some.inj otherDecoded)).2
      rw [← equal] at len
      simp at len
    simp [bottomLeaf,conjunctionEvaluation,gate,parts]

theorem exact_BottomFrontFit : BottomFrontFit := by
  intro V Ann syntaxFit annFit entries heads old original tag q cert r fs decoded
  by_cases seven : tag = 7
  · subst tag
    rw [bottomFront,if_pos rfl]
    exact checkLeaf V Ann syntaxFit annFit entries heads q cert r fs decoded
  · rw [bottomFront,if_neg seven]
    exact original tag q cert r fs decoded

#print axioms exact_BottomFrontFit
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleBottomFrontNumericProofV1
