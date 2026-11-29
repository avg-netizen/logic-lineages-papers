module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEarlierTermTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixStageValueTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1

def MatrixProjectedConsTape : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth head tail headResult tailResult : OTerm α),
    let R := singletonMatrixStage bound
    D B Γ (eqn (suc prior) (pairTerm depth (rawCons head tail))) →
    D B Γ (contextualTable R old input prior) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc headResult) ![input,depth,head]) →
    D B Γ (programGraph (matrixArgumentValue bound) tailResult ![input,depth,tail]) →
    D B Γ (programGraph matrixArgs (rawCons headResult tailResult) ![prior,old,input,z])

/-- The exact argument projection on a physical cons. Neither recursive
projection requires a paired result at the initial bare-zero row. -/
def MatrixProjectedCons : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth head tail headResult tailResult : OTerm α),
    D B Γ (programGraph (singletonMatrixValue bound) (suc headResult) ![input,depth,head]) →
    D B Γ (programGraph (matrixArgumentValue bound) tailResult ![input,depth,tail]) →
    D B Γ (programGraph (matrixArgumentValue bound) (rawCons headResult tailResult)
      ![input,depth,rawCons head tail])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedConsTargetsV1
