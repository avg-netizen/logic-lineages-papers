module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2

/-- The bound leaf of the literal numbered raw cancellation. No decoded
term or numerical-semantic reflection enters the original context. -/
def MatrixBoundCancellation : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg amount cutoff ty index raised expected : OTerm α),
    let raw := namedTerm 1 ty index
    D B Γ (programGraph matrixShiftValue (suc raised) ![suc amount,cutoff,raw]) →
    D B Γ (programGraph matrixShiftValue (suc expected) ![amount,cutoff,raw]) →
    D B Γ (programGraph (singletonMatrixValue (boundInstance H)) (suc expected)
      ![arg,OrdinaryArithmetic.addTerm amount cutoff,raised])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationBoundTargetsV1
