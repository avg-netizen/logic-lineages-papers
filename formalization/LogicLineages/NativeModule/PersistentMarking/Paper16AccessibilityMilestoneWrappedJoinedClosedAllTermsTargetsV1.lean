module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneTypedRowsTargetsV2

/-! Close the original all-terms ID₁ sentence on the same installed window
using its finite type split and actual joined typed membership rule. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedClosedAllTermsTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2
  (InstalledWindow CarrierTypingCases TypedCarrierComputability AllTerms)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (JoinedAt)

def ClosedAllTermsFromJoined : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat),
    JoinedAt A L₀ U c → CarrierTypingCases A c →
    TypedCarrierComputability A c → AllTerms A c

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedClosedAllTermsTargetsV1
