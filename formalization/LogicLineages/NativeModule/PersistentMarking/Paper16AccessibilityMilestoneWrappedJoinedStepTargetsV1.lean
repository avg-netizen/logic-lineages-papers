module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorStepExtTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneLambdaStepTargetsV2

/-! The original bound and lambda direct-step rows, in the same source body
as the constructor-extended raw checker. They keep the actual least and its
header guard, with the original selected destination in both cases. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStepTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedTyped (chosenH)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalLiteralJoinedRawFunctionLiftProof (selectedJoinedRaw)
open NumberedWindowInternalLiteralBetaLeafProof (withBetaLeaf)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open NumberedWindowInternalLiteralStrictMeasuredScratchProof (measuredStrictCover)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorStepExtTargetsV1 (constructorExt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneBoundStepTargetsV2 (BoundStep)
open Paper16AccessibilityMilestoneLambdaStepTargetsV2 (LambdaStep)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headOther)
open Paper16AccessibilityMilestoneTypeFrontWindowTargetsV2 (StoredTypeLeaf)

def BoundStepOnConstructorWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (base : Program 2) (Tg V baseM Vb : Program 1) (U : Program 2)
    (leaves : Nat → Program 3) (other L₁ W₀ : Program 3) (Qc : ConstructorPrograms),
    A.raw = constructorExt S K (measuredStrictCover V A.typeGuard baseM)
      A.contextGuard A.typeGuard A.scalar W₀ A.least (chosenH A.probes W) Qc
      (selectedJoinedRaw s base Tg V A.typeGuard baseM
        (withBetaLeaf Vb U (headFrontLeaf leaves)) (lambdaFallback (headOther other))) →
    A.least = guardedLeast (headerLeast L₁) →
    StoredTypeLeaf 3 1 base →
    ∀ c : Nat, BoundStep A c

def LambdaStepOnConstructorWindow : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (s : Settings) (base : Program 2) (Tg V baseM Vb : Program 1) (U : Program 2)
    (leaves : Nat → Program 3) (other L₁ W₀ : Program 3) (Qc : ConstructorPrograms),
    A.raw = constructorExt S K (measuredStrictCover V A.typeGuard baseM)
      A.contextGuard A.typeGuard A.scalar W₀ A.least (chosenH A.probes W) Qc
      (selectedJoinedRaw s base Tg V A.typeGuard baseM
        (withBetaLeaf Vb U (headFrontLeaf leaves)) (lambdaFallback (headOther other))) →
    A.least = guardedLeast (headerLeast L₁) →
    StoredTypeLeaf 3 1 base →
    ∀ c : Nat, CarrierTypingCases A c → LambdaStep A c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStepTargetsV1
