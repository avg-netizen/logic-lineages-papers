module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaApplicationComputabilityProof

/-! The original searched targetTyped row follows from actual carrier typing and
application output on the same installed body. No neutral inversion premise is used. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTargetTypingTargetsV1
open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalLiteralBetaApplicationComputabilityProof (ApplicationOutput)
open NumberedWindowInternalLiteralNeutralAtomProof (neutralSource)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp)
open Paper16AccessibilityMilestoneBetaTargetProgramSearchedTypingTargetsV1 (SearchedTargetTyped)

def TargetTypedFromOutput : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (C : Program 3) (s : Settings) (U : Program 2) (c : Nat),
    CarrierTypingCases A c → ApplicationOutput A.presentation (windowApp A) neutralSource c →
    SearchedTargetTyped A C s U c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTargetTypingTargetsV1
