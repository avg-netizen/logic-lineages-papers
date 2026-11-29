module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2

/-! From the actual fixed-body physical witness step to the exact
bounded replacement used by the contextual singleton path. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessFromStepTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.SourcePresentation (sourceBody)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessTargetsV1 (BoundedContextWitnessAt)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2 (BoundedContextStepAt)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def BoundedContextWitnessFromStep : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (Q : Program 3),
    BoundedContextStepAt Q A.raw (sourceBody A.presentation c) → BoundedContextWitnessAt A c Q

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextBoundedWitnessFromStepTargetsV1
