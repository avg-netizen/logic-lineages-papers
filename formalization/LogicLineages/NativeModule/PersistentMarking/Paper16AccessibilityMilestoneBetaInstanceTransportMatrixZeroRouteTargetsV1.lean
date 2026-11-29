module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroKeyTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)

def MatrixNoTermHeader (bound : Program 3) (B : Positive (Fin 1)) {α : Type}
    (Γ : List (Formula α)) (raw : OTerm α) : Prop :=
  ∀ tag arity atTag, (tag,arity,atTag) ∈ matrixTermCases bound →
    D B Γ (unary (nodeGood (literal 1 tag) arity) z raw)

/-- An unsupported term header reports zero in the term column, including
the initial key and sparse gaps. These are actual branch rejections. -/
def MatrixTermZeroRoute : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw : OTerm α),
    MatrixNoTermHeader bound B Γ raw →
    D B Γ (programGraph (singletonMatrixValue bound) (suc z) ![input,depth,raw])

/-- Nil and every rejected sparse cell report zero in the argument column. -/
def MatrixArgsZeroRoute : Prop :=
  ∀ (bound : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth raw : OTerm α),
    D B Γ (unary cellGood z raw) →
    D B Γ (programGraph (matrixArgumentValue bound) z ![input,depth,raw])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1
