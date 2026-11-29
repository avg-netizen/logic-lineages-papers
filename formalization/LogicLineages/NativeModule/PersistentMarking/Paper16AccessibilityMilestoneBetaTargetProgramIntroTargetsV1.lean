module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramIntroTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp windowHop)
open Paper16AccessibilityMilestoneLambdaInvariantTargetsV2 (betaTarget)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram betaCertificate)

variable {S : Spine.Signature} {K : List Ty} {W : List ProbeTy}

/-- Introduce the beta graph at a certified physical hop, using the
application address selected by the original guarded application. -/
def BetaTargetIntro (A : InstalledWindow S K W) (U : Program 2) (c : Nat) : Prop :=
  ∀ (α : Type) (Γ : List (Formula α)) (x u w t hd : OTerm α),
    D A.presentation c Γ (accepts (windowApp A) x u t) →
    D A.presentation c Γ (programGraph (betaCertificate U) hd ![x,u,w]) →
    D A.presentation c Γ (programGraph (windowHop A) (suc z) ![t,hd,w]) →
    D A.presentation c Γ (betaTarget (betaProgram A U) x u w)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramIntroTargetsV1
