module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationBoundTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2

/-- Delete any original bound position inside the inserted shift gap.
The two physical shift reports and both original-calculus interval bounds
are explicit; no decoded-term reflection or bound-hit oracle is used. -/
def MatrixBoundGapCancellation : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg amount cutoff position ty index raised expected : OTerm α),
    let raw := namedTerm 1 ty index
    D B Γ (ltF cutoff (suc position)) →
    D B Γ (ltF position (suc (OrdinaryArithmetic.addTerm amount cutoff))) →
    D B Γ (programGraph matrixShiftValue (suc raised) ![suc amount,cutoff,raw]) →
    D B Γ (programGraph matrixShiftValue (suc expected) ![amount,cutoff,raw]) →
    D B Γ (programGraph (singletonMatrixValue (boundInstance H)) (suc expected)
      ![arg,position,raised])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationBoundTargetsV1
