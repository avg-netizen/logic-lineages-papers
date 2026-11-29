module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroKeyTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualRow)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)

/-- At the selected initial pair key the original scratch stores bare zero. -/
def MatrixInitialRow : Prop :=
  ∀ (R : Program 4) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (input : OTerm α),
    D B Γ (contextualRow R z input z)

def MatrixZeroKeyValues : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw : OTerm α),
    D B Γ (eqn (pairTerm depth raw) z) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc z) ![input,depth,raw]) ∧
    D B Γ (programGraph (matrixArgumentValue bound) z ![input,depth,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroKeyTargetsV1
