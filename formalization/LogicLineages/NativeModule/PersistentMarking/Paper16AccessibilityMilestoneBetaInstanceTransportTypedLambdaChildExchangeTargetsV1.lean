module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScalarEdgeTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportTypedLambdaChildExchangeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons suc z)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalCoverNumberedTypeWindowTargets (numberedTypeWindow)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparseScalarEdge (edgeGraph)
open Paper16AccessibilityMilestoneBetaTargetProgramFormedWindowTargetsV1

/-- Combine the immediate raw body exchange with the exact earlier
typing of the two admitted literal lambdas, at the original pushed
context and their common arrow codomain. -/
def TypedFormedLambdaChildExchange : Prop :=
  ∀ (s : Settings) (seed X : Program 2) (T V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx bind cod q r : OTerm α),
    let Q := joinedAuxiliaryWindow s (formedResultBase s seed T) T V TV M
    D B Γ (windowAt Q ctx (rawCons bind cod) (lambdaTerm bind q)) →
    D B Γ (windowAt Q ctx (rawCons bind cod) (lambdaTerm bind r)) →
    D B Γ (programGraph X (suc z) ![q,r]) →
    D B Γ (edgeGraph X (numberedTypeWindow s seed T) (rawCons bind ctx) cod q r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportTypedLambdaChildExchangeTargetsV1
