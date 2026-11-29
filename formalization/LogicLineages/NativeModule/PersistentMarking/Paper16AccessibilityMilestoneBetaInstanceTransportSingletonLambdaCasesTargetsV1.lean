module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonRankTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLayerTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc rawCons)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (selectedContextMemo)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

/-- The actual recursive graph at a lexical child gives the original
lambda step of the same table. The unchanged bound callback is shared
by both graph calls. -/
def MatrixLambdaIntro : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth bind body transformed childArgs : OTerm α),
    let R := singletonMatrixStage bound
    D B Γ (programGraph (selectedContextMemo R) (rawCons transformed childArgs) ![input,suc depth,body]) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc (lambdaTerm bind transformed))
      ![input,depth,lambdaTerm bind body])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLambdaCasesTargetsV1
