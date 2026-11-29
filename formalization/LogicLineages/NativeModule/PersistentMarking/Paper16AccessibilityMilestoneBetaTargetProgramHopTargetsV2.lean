module

public import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalOneHopInversionProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAddressedChildReportsProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramHopTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z hopCodeTerm)
open NumberedWindowInternalSparsePathSuccessfulAdvanceTargets (hopCalls)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalLiteralAddressedChildReportsProof (hop)

/-- Inversion on a known one-hop envelope, preserving the exact raw
source, witness and destination that the program supplied. -/
def LiteralHopCalls : Prop :=
  ∀ (cv tv : Program 1) (raw : Program 5) (L : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (x y ctx ty before after q witness r : OTerm α),
    D B Γ (addressReport x ctx ty before) →
    D B Γ (addressReport y ctx ty after) →
    D B Γ (programGraph (hop cv tv raw L) (suc z) ![x,hopCodeTerm after q witness r,y]) →
    D B Γ (hopCalls raw L ctx ty before (hopCodeTerm after q witness r) after q witness r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramHopTargetsV2
