module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixConsArgsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z rawCons)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable selectedContextMemo)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1

/-- The list cons uses the earlier head term and the actual observed
earlier tail argument value. The tail's underlying row may be the
initial zero, as occurs at depth zero with an empty tail. -/
def MatrixArgsConsValueTape : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth head tail headTerm headArgs tailArgs : OTerm α),
    let R := singletonMatrixStage bound
    D B Γ (eqn (suc prior) (pairTerm depth (rawCons head tail))) →
    D B Γ (contextualTable R old input prior) →
    D B Γ (programGraph (selectedContextMemo R) (rawCons headTerm headArgs) ![input,depth,head]) →
    D B Γ (programGraph (matrixArgumentValue bound) tailArgs ![input,depth,tail]) →
    D B Γ (programGraph matrixArgs (rawCons headTerm tailArgs) ![prior,old,input,z])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixConsArgsTargetsV1
