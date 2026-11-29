module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAdmittedOpenRowsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedClosedAllTermsTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyTargetsV4
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAdmittedPushTargetsV1
/-! Assemble original scoped OpenRows at the actual admitted stack. All
external row and all-terms interfaces stay unchanged; no stack equality. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAdmittedAllTermsTargetsV1
open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowArithmeticTyCode (encodeTy)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead headRankBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneStructuralStackAdmittedTargetsV1 (admittedStack)
open Paper16AccessibilityMilestoneStructuralStackAdmittedPushTargetsV1 (BoundPushRow)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp JoinedAt)
open Paper16AccessibilityMilestoneBoundStepTargetsV2 (BoundStep)
open Paper16AccessibilityMilestoneLambdaStepTargetsV2 (LambdaStep)
open Paper16AccessibilityMilestoneRawDepthChildShapeTargetsV1 (StructuralShapeRow)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10 (selectedOrderedConstructors SuppliedBetaRows)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV12 (RemainingRows)
open Paper16AccessibilityMilestoneOpenRowsTargetsV4 (OpenRows)

open Paper16AccessibilityMilestoneTargetsV2 (AllTerms)
open Paper16AccessibilityMilestoneGeneralSeedLeastTargetsV2 (GeneralSeedLeast)
def AdmittedAllTerms : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (L0 : Program 3) (U : Program 2) (c : Nat)
    (Q bt : Program 3) (seed bf ef : Program 2),
    let P := admittedStack A.scalar A.contextGuard A.least seed constructorHead
      (constructorArgument A.scalar (guardedChildLeast Q A.least) (K.map encodeTy))
    let Co := selectedOrderedConstructors A Q bf ef
    DecisionSourceUniverse.Closed K →
    A.probes.applicationGuard = windowApp A → JoinedAt A L0 U c → CarrierTypingCases A c →
    BoundStep A c → LambdaStep A c → GeneralSeedLeast A c → StructuralShapeRow A c P → SuppliedBetaRows A L0 U c bt →
    BoundPushRow A c P → RemainingRows A L0 U c P Co (headRankBound S K) bt →
    AllTerms A c
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleAdmittedAllTermsTargetsV1
