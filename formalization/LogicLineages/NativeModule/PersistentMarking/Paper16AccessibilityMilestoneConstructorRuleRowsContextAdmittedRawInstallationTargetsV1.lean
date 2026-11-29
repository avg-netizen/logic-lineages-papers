module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSourceFrontTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralStrictDualChildProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaFrameProof

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1

open Spine NumberedWindowSyntax
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowInternalSparseRawTickTargets (ActualRoot)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax ActualPackedWindow)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualRawCalibration)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root)
open NumberedWindowInternalLiteralAuxRootLeaf (leafAtAuxiliary)
open NumberedWindowInternalLiteralCoveredMemo (coveredMemoWindow)
open NumberedWindowInternalLiteralStrictSealedWindowProof (strictSealedWindow)
open NumberedWindowInternalLiteralStrictDualChildProof (strictDualRaw)
open NumberedWindowInternalLiteralAtomicRawGuardProof (guardedRaw)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaFallback)
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headOther)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)

/-- The selected strict-dual raw machine with the typed constructor callback
under the original head, lambda, descending, atomic and auxiliary wrappers. -/
def typedStrictDualRaw (C : Program 3) (s : Settings) (leaf : Nat → Program 3) (Ann : Program 1)
    (rawBase base : Program 2) (rawT V T : Program 1) : Program 5 :=
  guardedRaw (strictDualRaw C s leaf (lambdaFallback (headOther (typedConstructorFrames Ann)))
    rawBase base rawT V T)

def AdmittedStrictDualRawCalibration : Prop :=
  ∀ (S : Signature) (K : List Ty), DecisionSourceUniverse.Closed K →
  ∀ (C : Program 3) (leaf : Nat → Program 3) (Ann : Program 1)
    (rawBase base : Program 2) (rawT V T : Program 1),
    let s := fixed S K
    AnnotationTypeFit Ann →
    ActualRoot (NumberedWindowConcreteCheckers.root S.entries s) (root (leafAtAuxiliary leaf)) →
    ActualRawSyntax V →
    ActualPackedWindow s (coveredMemoWindow C s rawBase rawT V) →
    ActualPackedWindow s (strictSealedWindow C s base T) →
    ActualRawCalibration S.entries s (typedStrictDualRaw C s leaf Ann rawBase base rawT V T)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawInstallationTargetsV1
