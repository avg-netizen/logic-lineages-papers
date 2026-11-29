module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftReportTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z unary)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2

/-- The physical shift-hit wrapper uses the actual cutoff-zero report.
Its regular Program3 counterpart uses the supplied original cutoff. -/
def OpenMatrixShiftReport : Prop :=
  ∀ (V : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw amount cutoff out : OTerm α),
    D B Γ (unary V (suc z) raw) →
    (D B Γ (programGraph (matrixShift V) out ![amount,cutoff,raw]) ↔
      D B Γ (programGraph matrixShiftValue out ![amount,cutoff,raw])) ∧
    (D B Γ (programGraph (matrixShiftHit V) out ![raw,amount]) ↔
      D B Γ (programGraph matrixShiftValue out ![amount,z,raw]))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftReportTargetsV1
