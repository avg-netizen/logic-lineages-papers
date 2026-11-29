module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapSwapTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseRebuildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralCount (permutation)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1 (scratchEraseHit)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseTargetsV1 (mappedEraseAtRaw)

/-- Lift the actual mapped residual across the untouched mapped head,
then exchange the deleted value into the distinguished cons position. -/
def ScratchMappedEraseRebuild : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tail needle subCode subRest arg depth mappedHead mappedNeedle
      mappedRaw mappedTail mappedRest mappedSubRest rebuilt : OTerm α),
    D B Γ (mappedEraseAtRaw F tail) →
    D B Γ (scratchEraseHit tail needle subCode subRest) →
    D B Γ (programGraph F mappedNeedle ![arg,depth,needle]) →
    D B Γ (programGraph (scratchMap F) mappedTail ![tail,arg,depth]) →
    D B Γ (programGraph (scratchMap F) mappedSubRest ![subRest,arg,depth]) →
    D B Γ (consGraph mappedRaw mappedHead mappedTail) →
    D B Γ (consGraph mappedRest mappedHead mappedSubRest) →
    D B Γ (consGraph rebuilt mappedNeedle mappedRest) →
    D B Γ (programGraph permutation (suc z) ![mappedRaw,rebuilt])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedEraseRebuildTargetsV1
