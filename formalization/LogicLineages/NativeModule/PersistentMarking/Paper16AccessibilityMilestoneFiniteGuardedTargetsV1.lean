module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV7
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteFrontOpenRowsTargetsV5

/-! One actual finite literal window with a common typed slot selector, with every prerequisite of the selected
nine-residual-field all-terms join on that same witness. No residual field is
asserted by this interface. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFiniteGuardedTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchOriginalWindowTargets (sourceWindow)
open Paper16AccessibilityMilestoneTargetsV2
  (InstalledWindow CarrierTypingCases TypedCarrierComputability AllTerms)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp JoinedAt)
open Paper16AccessibilityMilestoneBoundStepTargetsV2 (BoundStep)
open Paper16AccessibilityMilestoneLambdaStepTargetsV2 (LambdaStep)
open Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2 (GeneralSeedLeast)
open Paper16AccessibilityMilestoneBetaTargetProgramOutcomeTargetsV1 (TargetOutcome)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRankBound)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV7

def FiniteGuardedAllTerms : Prop :=
  ∀ (front : (Nat → Program 3) → Nat → Program 3)
    (frontFit : ∀ (xs : NumberedWindowCopyAlgorithm.Entries) (heads : List Nat)
      (leaves : Nat → Program 3),
      NumberedWindowInternalLiteralRootDispatchNumericProof.LeafFit
        (NumberedWindowRootDispatchAlgorithm.fixed xs heads) leaves →
      NumberedWindowInternalLiteralRootDispatchNumericProof.LeafFit
        (NumberedWindowRootDispatchAlgorithm.fixed xs heads) (front leaves))
    (S : Spine.Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
    ∃ (A : InstalledWindow S K (sourceWindow K)) (L₀ : Program 3) (U : Program 2) (slotGuard : Program 3),
      NumberedWindowInternalSparseTypedRawTargets.ActualPackedWindow
        (NumberedWindowArithmeticScalarTargets.fixed S K) slotGuard ∧
      NumberedWindowInternalSparsePathAdvanceTargets.ActualLeastCalibration
        (NumberedWindowArithmeticScalarTargets.fixed S K) A.least ∧
      A.probes.applicationGuard = windowApp A ∧
      ∀ c : Nat, JoinedAt A L₀ U c ∧ CarrierTypingCases A c ∧
        BoundStep A c ∧ LambdaStep A c ∧ GeneralSeedLeast A c ∧
        (TypedCarrierComputability A c → AllTerms A c) ∧ TargetOutcome A L₀ U c ∧
        ∀ (core : Program 3) (baseFuel extrasFuel : Program 2),
          Paper16AccessibilityMilestoneRawDepthChildShapeTargetsV1.StructuralShapeRow
            A c (selectedStack A slotGuard core) ∧
          (RemainingRows A L₀ U c (selectedStack A slotGuard core)
            (selectedOrderedConstructors A slotGuard baseFuel extrasFuel) (headRankBound S K)
            (betaProgram A U) → AllTerms A c)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneFiniteGuardedTargetsV1
