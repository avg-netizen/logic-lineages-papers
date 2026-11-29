module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportRawExchangeProjectionTargetsV1

/-! The literal nonauxiliary fallback in the physical raw context memo. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxMemoTargetsV1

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

def OpenNonAuxRawMemoEquivalence : Prop :=
  ∀ (X : Program 2) (V : Program 1) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (q r : OTerm α),
    D B Γ (ltF z (pairTerm q r)) →
    D B Γ (unary termShape z q) →
    (D B Γ (programGraph (biAuxRawMemo X V) (suc z) ![q,r]) ↔
      D B Γ (programGraph X (suc z) ![q,r]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxMemoTargetsV1
