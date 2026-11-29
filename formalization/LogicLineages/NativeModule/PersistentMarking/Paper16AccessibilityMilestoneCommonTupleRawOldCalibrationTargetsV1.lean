module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleInstallTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafProof

/-! The specific typed lexical raw checker underlying the constructor wrapper.
The actual root is built from the selected source leaf and matrix instance.
No actual-root or raw calibration premise is left to the caller. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawOldCalibrationTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalLiteralRootDispatchNumericProof (LeafFit)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralBetaLeafProof (InstanceFit withBetaLeaf)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax ActualPackedWindow)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualRawCalibration)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1 (typedStrictDualRaw)

def SelectedTypedRawCalibration : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
  ∀ (C : Program 3) (V Ann : Program 1) (U : Program 2) (base : Program 2)
    (T : Program 1) (oldLeaf : Nat → Program 3),
    let s := fixed S K
    ActualRawSyntax V → InstanceFit U → AnnotationTypeFit Ann →
    LeafFit (NumberedWindowRootDispatchAlgorithm.fixed S.entries s.window.2) (leafAtAuxiliary oldLeaf) →
    ActualPackedWindow s (coveredMemoWindow C s base T V) →
    ActualPackedWindow s (strictSealedWindow C s base T) →
    ActualRawCalibration S.entries s
      (typedStrictDualRaw C s (withBetaLeaf V U (headFrontLeaf (leafAtAuxiliary oldLeaf))) Ann base base T V T)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleRawOldCalibrationTargetsV1
