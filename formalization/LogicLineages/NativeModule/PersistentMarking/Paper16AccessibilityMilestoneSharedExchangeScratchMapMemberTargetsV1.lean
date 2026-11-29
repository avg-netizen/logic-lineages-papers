module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipTargets

/-! Actual membership of a reported image in the original ordered map.
The index proof supplies the image separately. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)

def OpenScratchMapMemberImage : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth source mapped picked image : OTerm α),
    D B Γ (memberGraph source picked) →
    D B Γ (programGraph (scratchMap F) mapped ![source,arg,depth]) →
    D B Γ (programGraph F image ![arg,depth,picked]) →
    D B Γ (memberGraph mapped image)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberTargetsV1
