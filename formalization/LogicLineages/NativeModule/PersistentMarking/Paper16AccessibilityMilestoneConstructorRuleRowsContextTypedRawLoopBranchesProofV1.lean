module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicTickNumericProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxFallbackDefinitions
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontNumericProofV2
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAuxFallbackNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopBranchesProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalSparsePathEnvelope (run nodeGood)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparseRawFunctionFrame (encodeFrame onRaw)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowInternalSparseRawTick (fallbackValue tagFiveTest)
open NumberedWindowInternalSparseRawTickTargets (ActualFallback)
open NumberedWindowInternalSparseRawTickNumericASTProof (tagFiveZero)
open NumberedWindowInternalLiteralLambdaFrameProof
  (lambdaFallback lambdaWitnessTest lambdaWitnessShape lambdaHeadTest otherLambdaCases)
open NumberedWindowInternalLiteralLambdaFrameNumericProof (exact_LiteralLambdaFallback)
open NumberedWindowInternalLiteralAtomicTickNumericProof
  (atomicFallback exact_LiteralAtomicFallbackCalibration)
open NumberedWindowInternalLiteralAtomicRawGuardProof (freeTest bottomTest)
open NumberedWindowInternalLiteralAuxFallback (auxiliaryFallback sourceIsAux)
open NumberedWindowInternalLiteralAuxFallbackNumericProof (exact_AuxiliaryFallback)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther headTest)
open Paper16AccessibilityMilestoneSourceFrontNumericProofV2 (exact_HeadOtherFallback)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1 (completeContextFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteProofV1 (exact_CompleteContextFramesCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (constructorFocusWitness typedFallbackValue)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1 (TypedFallbackCalibration)

private theorem replayBranch (Ann : Program 1) (F : Program 3 → Program 3) (p : Program 3)
    (typed : TypedFallbackCalibration Ann p)
    (baseline : ActualFallback (F completeContextFrames))
    (locality : ∀ (x y : Program 3) (v : List.Vector Nat 3), evaluate x v = evaluate y v →
      evaluate (F x) v = evaluate (F y) v)
    (constructorBranch : ∀ q w r, constructorFocusWitness w = true →
      (∀ x, evaluate (F x) (tape q w r) = evaluate x (tape q w r)) ∨
      (∀ x, evaluate (F x) (tape q w r) = 0)) :
    TypedFallbackCalibration Ann (F p) := by
  intro q w r
  change evaluate (F p) (tape q w r) = _
  have sameFrame (same : typedFallbackValue Ann q w r = fallbackValue q w r) :
      evaluate (F p) (tape q w r) = encodeFrame (typedFallbackValue Ann q w r) := by
    have values : evaluate p (tape q w r) = evaluate completeContextFrames (tape q w r) :=
      (typed q w r).trans ((congrArg encodeFrame same).trans
        (exact_CompleteContextFramesCalibration q w r).symm)
    exact (locality _ _ _ values).trans ((baseline q w r).trans (congrArg encodeFrame same.symm))
  cases guard : constructorFocusWitness w with
  | false => exact sameFrame (by simp [typedFallbackValue,guard])
  | true =>
    cases prior : fallbackValue q w r with
    | none => exact sameFrame (by simp [typedFallbackValue,guard,prior])
    | some frame =>
      rcases constructorBranch q w r guard with keep | reject
      · exact (keep p).trans (typed q w r)
      · have denied := (reject completeContextFrames).symm.trans (baseline q w r)
        rcases frame with ⟨a,k,b⟩
        rw [prior] at denied
        exact False.elim ((Nat.succ_ne_zero _) denied.symm)

private theorem ctorLambdaZero (q w r : Nat) (ctor : constructorFocusWitness w = true) :
    evaluate lambdaWitnessTest (tape q w r) = 0 := by
  rw [lambdaWitnessTest,atSlot]
  change run lambdaWitnessShape w = 0
  have bit : run lambdaWitnessShape w = 0 ∨ run lambdaWitnessShape w = 1 := by
    unfold lambdaWitnessShape run nodeGood
    rw [conjunctionEvaluation]
    split <;> simp
  rcases bit with no | yes
  · exact no
  · rw [lambdaWitnessShape,nodeArity _ 1 w 1 (literalEvaluation 1 1 (w ::ᵥ nil))] at yes
    obtain ⟨fields,parsed,length⟩ := yes
    rcases fields with _ | ⟨child,_ | ⟨later,rest⟩⟩ <;> simp at length
    simp [constructorFocusWitness,parsed] at ctor

theorem exact_TypedHeadFallback (Ann : Program 1) (p : Program 3)
    (fit : TypedFallbackCalibration Ann p) : TypedFallbackCalibration Ann (headOther p) := by
  apply replayBranch Ann headOther p fit
    (exact_HeadOtherFallback completeContextFrames exact_CompleteContextFramesCalibration)
  · intro x y v same
    simp only [headOther,evalBranch,same]
  · intro q w r _
    by_cases pass : evaluate (headTest 1) (tape q w r) = 0
    · exact Or.inl (fun x => by simp only [headOther,evalBranch,if_pos pass])
    · exact Or.inr (fun x => by simp only [headOther,evalBranch,if_neg pass]; rfl)

theorem exact_TypedLambdaFallback (Ann : Program 1) (p : Program 3)
    (fit : TypedFallbackCalibration Ann p) : TypedFallbackCalibration Ann (lambdaFallback p) := by
  apply replayBranch Ann lambdaFallback p fit
    (exact_LiteralLambdaFallback completeContextFrames exact_CompleteContextFramesCalibration)
  · intro x y v same
    simp only [lambdaFallback,otherLambdaCases,evalBranch,same]
  · intro q w r ctor
    have tag := ctorLambdaZero q w r ctor
    by_cases pass : evaluate lambdaHeadTest (tape q w r) = 0
    · exact Or.inl (fun x => by simp only [lambdaFallback,otherLambdaCases,evalBranch,if_pos tag,if_pos pass])
    · exact Or.inr (fun x => by simp only [lambdaFallback,otherLambdaCases,evalBranch,if_pos tag,if_neg pass]; rfl)

theorem exact_TypedAtomicFallback (Ann : Program 1) (p : Program 3)
    (fit : TypedFallbackCalibration Ann p) : TypedFallbackCalibration Ann (atomicFallback p) := by
  apply replayBranch Ann atomicFallback p fit
    (exact_LiteralAtomicFallbackCalibration completeContextFrames exact_CompleteContextFramesCalibration)
  · intro x y v same
    simp only [atomicFallback,evalBranch,same]
  · intro q w r _
    by_cases free : evaluate (onRaw freeTest 0) (tape q w r) = 0
    · by_cases bottom : evaluate (onRaw bottomTest 0) (tape q w r) = 0
      · exact Or.inl (fun x => by simp only [atomicFallback,evalBranch,if_pos free,if_pos bottom])
      · exact Or.inr (fun x => by simp only [atomicFallback,evalBranch,if_pos free,if_neg bottom]; rfl)
    · exact Or.inr (fun x => by simp only [atomicFallback,evalBranch,if_neg free]; rfl)

theorem exact_TypedAuxiliaryFallback (Ann : Program 1) (p : Program 3)
    (fit : TypedFallbackCalibration Ann p) : TypedFallbackCalibration Ann (auxiliaryFallback p) := by
  apply replayBranch Ann auxiliaryFallback p fit
    (exact_AuxiliaryFallback completeContextFrames exact_CompleteContextFramesCalibration)
  · intro x y v same
    simp only [auxiliaryFallback,evalBranch,same]
  · intro q w r ctor
    by_cases pass : evaluate sourceIsAux (tape q w r) = 0
    · exact Or.inl (fun x => by simp only [auxiliaryFallback,evalBranch,if_pos pass])
    · have noFive : ¬ ∃ child, unpackNode w = some (5,[child]) := by
        rintro ⟨child,seen⟩
        simp [constructorFocusWitness,seen] at ctor
      have zero := tagFiveZero q w r noFive
      exact Or.inr (fun x => by simp only [auxiliaryFallback,evalBranch,if_neg pass,if_pos zero]; rfl)

#print axioms exact_TypedHeadFallback
#print axioms exact_TypedLambdaFallback
#print axioms exact_TypedAtomicFallback
#print axioms exact_TypedAuxiliaryFallback
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopBranchesProofV1
