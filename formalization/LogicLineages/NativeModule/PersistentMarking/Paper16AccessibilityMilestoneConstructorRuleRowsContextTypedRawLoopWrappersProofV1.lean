module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaContextOwnRunProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopBranchesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBoundedFallbackNumericProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopWrappersProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof (vectorTwo)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowRawContextAlgorithm (Frame next)
open NumberedWindowInternalSparseRawFunctionFrame (encodeFrame)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open NumberedWindowInternalLiteralBoundedFallback (fallback clip)
open NumberedWindowInternalLiteralBoundedFallbackNumericProof (exact_ClipNone exact_ClipSmaller)
open NumberedWindowRawContextOwnFuelProof (exact_ContextWitnessDescends)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1
  (typedConstructorFrames typedFallbackValue constructorFocusWitness sameFrameType)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesProofV1 (exact_TypedConstructorFrameEvaluation)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1 (TypedFallbackCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopBranchesProofV1
  (exact_TypedHeadFallback exact_TypedLambdaFallback exact_TypedAtomicFallback exact_TypedAuxiliaryFallback)

private theorem contained (Ann : Program 1) (q w r : Nat) (frame : Frame)
    (kept : typedFallbackValue Ann q w r = some frame) : fallbackValue q w r = some frame := by
  cases guard : constructorFocusWitness w with
  | false => simpa [typedFallbackValue,guard] using kept
  | true =>
    cases old : fallbackValue q w r with
    | none => simp [typedFallbackValue,guard,old] at kept
    | some previous =>
      cases good : sameFrameType Ann previous with
      | false => simp [typedFallbackValue,guard,old,Option.filter,good] at kept
      | true => simpa [typedFallbackValue,guard,old,Option.filter,good] using kept

theorem exact_TypedBoundedFallback (Ann : Program 1) (p : Program 3)
    (fit : TypedFallbackCalibration Ann p) : TypedFallbackCalibration Ann (fallback p) := by
  intro q w r
  unfold fallback
  rw [evaluate,vectorTwo]
  change evaluate clip (evaluate p (q ::ᵥ w ::ᵥ r ::ᵥ nil) ::ᵥ w ::ᵥ nil) = _
  rw [fit]
  cases outcome : typedFallbackValue Ann q w r with
  | none => exact exact_ClipNone w
  | some frame =>
    have old := contained Ann q w r frame outcome
    obtain ⟨a,k,b⟩ := frame
    cases decoded : unpackNode w with
    | none => simp [fallbackValue,decoded] at old
    | some node =>
      obtain ⟨tag,fields⟩ := node
      have step : next tag fields q r = some (a,k,b) := by
        simpa [fallbackValue,decoded] using old
      exact exact_ClipSmaller a k b w (exact_ContextWitnessDescends decoded step)

theorem exact_TypedPhysicalFallback (Ann : Program 1) :
    TypedFallbackCalibration Ann (fullLambdaFallback (headOther (typedConstructorFrames Ann))) :=
  exact_TypedAuxiliaryFallback Ann _ (exact_TypedAtomicFallback Ann _ (exact_TypedBoundedFallback Ann _
    (exact_TypedLambdaFallback Ann _
      (exact_TypedHeadFallback Ann _ (exact_TypedConstructorFrameEvaluation Ann)))))

#print axioms exact_TypedBoundedFallback
#print axioms exact_TypedPhysicalFallback
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopWrappersProofV1
