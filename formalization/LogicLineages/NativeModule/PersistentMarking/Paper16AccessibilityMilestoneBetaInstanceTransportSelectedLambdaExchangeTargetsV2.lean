module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoUnfoldingProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSelectedLambdaExchangeTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalLiteralBiAuxBaseWindowLiftProof (joinedBiAuxBase)
open NumberedWindowInternalLiteralTypedMemoUnfoldingProof (recursiveTypedMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportLambdaExchangeTargetsV2
open Paper16AccessibilityMilestoneStructuralStackBoundExchangeTargetsV1 (boundEdgeFront)

def OpenSelectedLambdaExchange : Prop :=
  ∀ (s : Settings) (X base : Program 2) (T Vf V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty dom child target : OTerm α) (goal : Formula α),
    let Base := joinedBiAuxBase s (boundEdgeFront (lambdaExchangeFront X Vf)) base T V TV M
    D B Γ (acceptEdge (recursiveTypedMemo Base) ctx ty (lambdaTerm dom child) target) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (dom' child' : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (target.relabel j) (lambdaTerm dom' child')) →
      D B Δ (eqn (dom.relabel j) dom') →
      D B Δ (programGraph X (suc NumberedWindowInternalSparsePathEnvelopeTargets.z)
        ![child.relabel j,child']) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSelectedLambdaExchangeTargetsV2
