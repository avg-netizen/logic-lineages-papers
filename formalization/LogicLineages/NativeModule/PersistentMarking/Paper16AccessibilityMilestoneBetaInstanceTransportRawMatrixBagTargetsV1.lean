module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV1 (matrixScratchInputs)

/-- Transport an accepted original scratch comparator on the two parsed
sparse lists across either instantiation of the physical matrix. -/
def RawMatrixBagTransport : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth beforeLeft beforeRight scratchLeft scratchRight afterLeft afterRight : OTerm α)
    (goal : Formula α),
    D B Γ (matrixScratchInputs bound beforeLeft input depth scratchLeft afterLeft) →
    D B Γ (matrixScratchInputs bound beforeRight input depth scratchRight afterRight) →
    D B Γ (programGraph permutation (suc z) ![scratchLeft,scratchRight]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (imageLeft imageRight : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc imageLeft) (afterLeft.relabel j)) →
      D B Δ (parserGraph (suc imageRight) (afterRight.relabel j)) →
      D B Δ (programGraph permutation (suc z) ![imageLeft,imageRight]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawMatrixBagTargetsV1
