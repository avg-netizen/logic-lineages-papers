module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickFallbackChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericThinChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open List.Vector
open NumberedWindowFieldAlgorithm (unpackNode)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalLiteralLambdaFrameNumericProof (exact_LiteralLambdaFrameValue)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTest lambdaWitnessShape chosenLambdaFrame)
open NumberedWindowInternalSparsePathEnvelope (run nodeGood)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw tagFiveNext chosenFrame encodeFrame)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericThinChecks (exact_AllRawFunctionFrame)
open NumberedWindowInternalSparseRawTick (fallbackValue)
open NumberedWindowInternalSparseRawTickFallbackChecks (exact_ConcreteFallback)
open NumberedWindowInternalSparseRawTickTargets (ActualFallback)
open NumberedWindowRawContextAlgorithm (context next)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (withConstructorFrames frameWitness)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameProofV1 (exact_ConstructorFrameCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteTargetsV1

private theorem witnessValue (tag arity q w r : Nat) :
    evaluate (onRaw (nodeGood (literal 1 tag) arity) 1) (tape q w r) = 1 ↔
      ∃ fs, unpackNode w = some (tag,fs) ∧ fs.length = arity := by
  rw [atSlot]
  exact nodeArity _ _ _ _ (literalEvaluation 1 tag (w ::ᵥ nil))

private theorem witnessBit (tag arity q w r : Nat) :
    evaluate (onRaw (nodeGood (literal 1 tag) arity) 1) (tape q w r) = 0 ∨
      evaluate (onRaw (nodeGood (literal 1 tag) arity) 1) (tape q w r) = 1 := by
  rw [atSlot]
  unfold run nodeGood
  rw [conjunctionEvaluation]
  split <;> simp

private theorem missed (tag arity q w r : Nat)
    (h : evaluate (onRaw (nodeGood (literal 1 tag) arity) 1) (tape q w r) = 0) :
    ¬ ∃ fs, unpackNode w = some (tag,fs) ∧ fs.length = arity := by
  intro yes
  have test := (witnessValue tag arity q w r).mpr yes
  exact Nat.zero_ne_one (h.symm.trans test)

private theorem remaining (q w r : Nat)
    (one : ¬ ∃ fs, unpackNode w = some (1,fs) ∧ fs.length = 1)
    (two : ¬ ∃ fs, unpackNode w = some (2,fs) ∧ fs.length = 2)
    (three : ¬ ∃ fs, unpackNode w = some (3,fs) ∧ fs.length = 2)
    (four : ¬ ∃ fs, unpackNode w = some (4,fs) ∧ fs.length = 2) :
    tagFiveNext q w r = fallbackValue q w r := by
  unfold tagFiveNext fallbackValue
  cases parsed : unpackNode w with
  | none => rfl
  | some p =>
    obtain ⟨tag,fields⟩ := p
    simp only [Option.bind_eq_bind,Option.bind_some]
    split
    · rename_i _ k eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      rfl
    · rename_i other
      have notFive : ¬ ∃ k, (tag,fields) = (5,[k]) := by
        rintro ⟨k,eq⟩
        exact other k (congrArg some eq)
      unfold next
      cases hq : unpackNode q with
      | none => rfl
      | some src =>
        cases hr : unpackNode r with
        | none => rfl
        | some dst =>
          simp only [Option.bind_eq_bind,Option.bind_some]
          unfold context
          split
          · exact False.elim (one ⟨_,parsed,rfl⟩)
          · exact False.elim (two ⟨_,parsed,rfl⟩)
          · exact False.elim (three ⟨_,parsed,rfl⟩)
          · exact False.elim (four ⟨_,parsed,rfl⟩)
          · exact False.elim (notFive ⟨_,rfl⟩)
          · rfl

private theorem lastFrames (q w r : Nat)
    (two : evaluate (frameWitness 2) (tape q w r) = 0)
    (three : evaluate (frameWitness 3) (tape q w r) = 0)
    (four : evaluate (frameWitness 4) (tape q w r) = 0) :
    evaluate lambdaAndFunctionFrames (tape q w r) = encodeFrame (fallbackValue q w r) := by
  rw [lambdaAndFunctionFrames,evalBranch]
  rcases witnessBit 1 1 q w r with no | yes
  · change evaluate lambdaWitnessTest (tape q w r) = 0 at no
    rw [no,if_pos rfl,exact_AllRawFunctionFrame]
    rw [remaining q w r (missed 1 1 q w r no) (missed 2 2 q w r two)
      (missed 3 2 q w r three) (missed 4 2 q w r four)]
  · obtain ⟨fields,parsed,length⟩ := (witnessValue 1 1 q w r).mp yes
    obtain ⟨k,rfl⟩ := List.length_eq_one_iff.mp length
    change evaluate lambdaWitnessTest (tape q w r) = 1 at yes
    rw [yes,if_neg (by decide : (1 : Nat) ≠ 0),exact_LiteralLambdaFrameValue q w r k parsed]
    simp [fallbackValue,parsed]

theorem exact_CompleteContextFramesCalibration : ActualFallback completeContextFrames := by
  intro q w r
  obtain ⟨other,fit⟩ := exact_ConcreteFallback
  have before := exact_ConstructorFrameCalibration other fit q w r
  rw [completeContextFrames,← before]
  unfold withConstructorFrames
  simp only [evalBranch]
  by_cases h₂ : evaluate (frameWitness 2) (tape q w r) = 0
  · simp only [if_pos h₂]
    by_cases h₃ : evaluate (frameWitness 3) (tape q w r) = 0
    · simp only [if_pos h₃]
      by_cases h₄ : evaluate (frameWitness 4) (tape q w r) = 0
      · simp only [if_pos h₄,lastFrames q w r h₂ h₃ h₄,fit q w r]
      · simp only [if_neg h₄]
    · simp only [if_neg h₃]
  · simp only [if_neg h₂]

#print axioms exact_CompleteContextFramesCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextCompleteProofV1
