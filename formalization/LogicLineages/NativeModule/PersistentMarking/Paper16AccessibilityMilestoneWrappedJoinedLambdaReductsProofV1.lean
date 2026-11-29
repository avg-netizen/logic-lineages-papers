module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaReductsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaInvariantProofV2

/-! Frozen target SHA-256 8279ec2ff2f2543e0c0983b81858757827d467013f636c989663303d14793f4a. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaReductsProofV1

open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (searchedBeta)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (LambdaInvariantRows)
open Paper16AccessibilityMilestoneLambdaInvariantProofV2 (exact_LambdaReductsFromRows)
open Paper16AccessibilityMilestoneWrappedJoinedLambdaReductsTargetsV1

theorem exact_LambdaReductsFromSearchedRows : LambdaReductsFromSearchedRows := by
  intro S K W A L₀ C s U c guard joined downward outcomeTarget targetOutcome targetTyped variableTarget
    step replay
  let bt := searchedBeta A C s U
  have rows : LambdaInvariantRows A L₀ U c bt :=
    ⟨outcomeTarget,targetOutcome,targetTyped,variableTarget,step,replay.variableInstanceStep,replay.instanceStep,
      fun τ α Γ w w' carrier _ computable path => downward τ α Γ w w' carrier computable path⟩
  exact exact_LambdaReductsFromRows S K W A L₀ U c bt guard joined rows

#print axioms exact_LambdaReductsFromSearchedRows

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedLambdaReductsProofV1
