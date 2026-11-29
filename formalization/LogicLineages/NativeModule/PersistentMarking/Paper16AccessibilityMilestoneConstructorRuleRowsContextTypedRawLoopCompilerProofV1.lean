module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTickProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunInitialProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopCompilerProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open NumberedWindowRawContextAlgorithm (RawRoot State)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (headTailOfCell cellAt)
open NumberedWindowInternalSparseRawFunctionFrame (encodeFrame)
open NumberedWindowInternalSparseRawTick (encodeState chosenTick)
open NumberedWindowInternalSparseRawTickTargets (ActualRoot)
open NumberedWindowInternalSparseRawRun
open NumberedWindowInternalSparseRawRunInitialProof (initial)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTickProofV1 (exact_EncodedTypedRawTick)

private theorem tickIterate (Ann : Program 1) (root : RawRoot) (fuel : Nat) (s : State) :
    typedTick Ann root (typedIterate Ann root fuel s) =
      typedIterate Ann root fuel (typedTick Ann root s) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih => exact ih (typedTick Ann root s)

private theorem stepValue (p other : Program 3) (fuel previous initial : Nat) :
    evaluate (step p other) (fuel ::ᵥ previous ::ᵥ initial ::ᵥ nil) =
      evaluate (chosenTick p other) (previous ::ᵥ nil) := by
  change evaluate (chosenTick p other) (List.Vector.ofFn (fun _ : Fin 1 => previous)) = _
  rw [vectorOne]

theorem exact_EncodedTypedRawIteration : EncodedTypedRawIteration := by
  intro Ann root p other hp ho fuel
  induction fuel with
  | zero => intro s; rfl
  | succ k ih =>
    intro s
    change evaluate (step p other) (k ::ᵥ
      evaluate (iterateState p other) (k ::ᵥ encodeState s ::ᵥ nil) ::ᵥ encodeState s ::ᵥ nil) = _
    rw [stepValue,ih s,exact_EncodedTypedRawTick Ann root p other hp ho]
    change encodeState (typedTick Ann root (typedIterate Ann root k s)) =
      encodeState (typedIterate Ann root k (typedTick Ann root s))
    rw [tickIterate]

private theorem flag (s : State) : evaluate cellHead (encodeState s ::ᵥ nil) = s.1.toNat :=
  (headTailOfCell (cellAt s.1.toNat (pack [encodeFrame s.2]))).1

private theorem runState (Ann : Program 1) (root : RawRoot) (p other : Program 3)
    (hp : ActualRoot root p) (ho : TypedFallbackCalibration Ann other) (q w r : Nat) :
    evaluate (ownState p other) (q ::ᵥ w ::ᵥ r ::ᵥ nil) =
      encodeState (typedIterate Ann root w (false,some (q,w,r))) := by
  let v := q ::ᵥ w ::ᵥ r ::ᵥ nil
  change evaluate (iterateState p other) (List.Vector.ofFn (fun i : Fin 2 =>
    evaluate ((![.projection 1,initialState] : Fin 2 → Program 3) i) v)) = _
  rw [vectorTwo]
  change evaluate (iterateState p other) (w ::ᵥ evaluate initialState v ::ᵥ nil) = _
  rw [initial q w r]
  exact exact_EncodedTypedRawIteration Ann root p other hp ho w (false,some (q,w,r))

theorem exact_OwnTypedRawRun : OwnTypedRawRun := by
  intro Ann root p other hp ho q w r
  let v := q ::ᵥ w ::ᵥ r ::ᵥ nil
  change evaluate cellHead (List.Vector.ofFn (fun _ : Fin 1 => evaluate (ownState p other) v)) = _
  rw [vectorOne]
  change evaluate cellHead (evaluate (ownState p other) v ::ᵥ nil) = _
  rw [runState Ann root p other hp ho q w r,flag] <;> rfl

#print axioms exact_EncodedTypedRawIteration
#print axioms exact_OwnTypedRawRun
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopCompilerProofV1
