module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoUnfoldingProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! A nonauxiliary base edge is precisely a nonauxiliary recursive typed edge on the same raw pair. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxEdgeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (z unary)
open NumberedWindowInternalSparseRawFunctionFrame (termShape)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def OpenNonAuxMemoBaseEquivalence : Prop :=
  ∀ (Base : Program 4) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty q r : OTerm α),
    D B Γ (ltF z (pairTerm q r)) →
    D B Γ (ltF z (pairTerm r q)) →
    D B Γ (unary termShape z q) → D B Γ (unary termShape z r) →
    (D B Γ (acceptEdge (recursiveTypedMemo Base) ctx ty q r) ↔
      D B Γ (acceptEdge Base ctx ty q r))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeNonAuxEdgeTargetsV1
