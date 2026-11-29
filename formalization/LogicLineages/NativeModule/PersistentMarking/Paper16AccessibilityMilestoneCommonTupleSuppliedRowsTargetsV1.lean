module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV12
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstApplicationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScopedInstLambdaTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStrictVariableStepTargetsV4
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeGeneralInstanceStepTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1
/-! Package the original seven residual and three beta rows without
changing programs, scope, stack, or the external AllTerms predicate. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSuppliedRowsTargetsV1
open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (StackPrograms)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsNeutralTargetsV1 (ConstructorStep)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10 (SuppliedBetaRows)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV12 (RemainingRows)
open Paper16AccessibilityMilestoneSharedExchangeInstApplicationTargetsV1 (InstApplicationAt)
open Paper16AccessibilityMilestoneSharedExchangeScopedInstLambdaTargetsV1 (ScopedInstLambdaAt)
open Paper16AccessibilityMilestoneSharedExchangeInstHeadTargetsV1 (InstHeadAt)
open Paper16AccessibilityMilestoneSharedExchangeStrictVariableStepTargetsV4 (StrictVariableStepAt)
open Paper16AccessibilityMilestoneSharedExchangeGeneralInstanceStepTargetsV1 (GeneralInstanceStepAt)
open Paper16AccessibilityMilestoneBetaTargetProgramFreshAssemblyTargetsV2 (SearchedVariableTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (searchedBeta SearchedTargetTyped)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedOutcomeTargetsV1 (SearchedTargetOutcome)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedBridgeTargetsV1 (SearchedOutcomeTarget)

def SuppliedRowsFromOriginalSuppliers : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (L0 C : Program 3) (s : Settings) (U : Program 2) (c : Nat) (P : StackPrograms)
    (Co : ConstructorPrograms) (N : Nat),
    let bt := searchedBeta A C s U
    InstApplicationAt A P c → ScopedInstLambdaAt A L0 U c P → InstHeadAt A P c →
    ConstructorStep A c P Co → SearchedVariableTarget A C s U c →
    StrictVariableStepAt A bt c → GeneralInstanceStepAt A bt c →
    SearchedTargetTyped A C s U c → SearchedTargetOutcome A L0 C s U c → SearchedOutcomeTarget A L0 C s U c →
    RemainingRows A L0 U c P Co N bt ∧ SuppliedBetaRows A L0 U c bt
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleSuppliedRowsTargetsV1
