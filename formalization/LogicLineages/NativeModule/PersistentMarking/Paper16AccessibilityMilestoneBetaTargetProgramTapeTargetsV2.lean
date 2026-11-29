module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTapeTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (hopCodeTerm)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open NumberedWindowInternalSparseApplicationFrontendTargets (parsedApplicationInputs)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (rawInstance betaCertificate)
open Paper16AccessibilityMilestoneBetaTargetProgramRootTargetsV2 (betaPayload)

/-- Open arithmetic normalization of the exact certificate produced by
the beta program on parsed operands and the addressed target. -/
def BetaTargetCertificateTape : Prop :=
  ∀ (U : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x u w ctx result dom cod fn arg sc st after r : OTerm α),
    D B Γ (parsedApplicationInputs x u ctx result dom cod fn arg) →
    D B Γ (addressReport w sc st after) →
    D B Γ (programGraph (rawInstance U) r ![x,u,w]) →
    D B Γ (programGraph (betaCertificate U)
      (hopCodeTerm after (auxiliaryTerm dom cod fn arg) (rootWitnessTerm betaPayload) r) ![x,u,w])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramTapeTargetsV2
