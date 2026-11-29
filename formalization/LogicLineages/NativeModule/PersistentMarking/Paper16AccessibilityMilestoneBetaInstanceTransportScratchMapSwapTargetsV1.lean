module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralCountConsShiftProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapSwapTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalLiteralCount (permutation)

/-- Adjacent entries swap in the actual literal permutation program,
including the case where the two mapped entry values coincide. -/
def ScratchAdjacentConsSwap : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (x y rest yt xt left right : OTerm α),
    D B Γ (consGraph yt y rest) →
    D B Γ (consGraph xt x rest) →
    D B Γ (consGraph left x yt) →
    D B Γ (consGraph right y xt) →
    D B Γ (programGraph permutation (suc z) ![left,right])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapSwapTargetsV1
