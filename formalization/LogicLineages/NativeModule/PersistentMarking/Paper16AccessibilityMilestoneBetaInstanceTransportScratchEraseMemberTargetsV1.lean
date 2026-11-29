module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralScratchEraseSuccessCasesProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseCasesTargetsV1

/-- Same physical erasure state and residual used by the original
reinsertion permutation. -/
def ScratchEraseMemberCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw needle : OTerm α) (goal : Formula α),
    D B Γ (memberGraph raw needle) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (code rest rebuilt : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (scratchEraseHit (raw.relabel j) (needle.relabel j) code rest) →
      D B Δ (consGraph rebuilt (needle.relabel j) rest) →
      D B Δ (programGraph permutation (suc z) ![raw.relabel j,rebuilt]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchEraseMemberTargetsV1
