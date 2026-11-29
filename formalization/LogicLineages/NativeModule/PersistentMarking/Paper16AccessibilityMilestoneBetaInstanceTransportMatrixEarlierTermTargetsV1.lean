module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonLookupTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEarlierTermTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralTypedContextMemoProof (contextualTable)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1

/-- The earlier term projection remains readable even if the underlying
row is the initial zero. This is the term analogue of the actual earlier
argument observation. -/
def MatrixEarlierTermValue : Prop :=
  ∀ (bound : Program 3) (depthProgram rawProgram : Program 4)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (prior old input depth raw out : OTerm α),
    let R := singletonMatrixStage bound
    let tape : Fin 4 → OTerm α := ![prior,old,input,z]
    D B Γ (contextualTable R old input prior) →
    D B Γ (ltF (pairTerm depth raw) (suc prior)) →
    D B Γ (programGraph depthProgram depth tape) →
    D B Γ (programGraph rawProgram raw tape) →
    D B Γ (programGraph (singletonMatrixValue bound) (suc out) ![input,depth,raw]) →
    D B Γ (programGraph (matrixChildTerm depthProgram rawProgram) out tape)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEarlierTermTargetsV1
