module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxRawMemoOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawExchangeProjectionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalLiteralBiAuxRawMemoOpenProof (biAuxRawMemo)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

/-- The nonauxiliary source of the actual positive raw pair forces the
original two-field fallback. The derivation reads the actual preceding
scratch row and does not reflect calibration on open terms. -/
def OpenNonAuxRawMemoProjection : Prop :=
  ∀ (X : Program 2) (V : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (source target : OTerm α),
    D B Γ (ltF z (pairTerm source target)) →
    D B Γ (unary termShape z source) →
    D B Γ (programGraph (biAuxRawMemo X V) (suc z) ![source,target]) →
    D B Γ (programGraph X (suc z) ![source,target])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawExchangeProjectionTargetsV1
