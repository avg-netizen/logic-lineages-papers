module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelopeTargets (z rawCons unary)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1

def MatrixGapCancellationAtoms : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty arg amount cutoff position raised expected : OTerm α),
    (∀ name : OTerm α,
      D B Γ (cancellationTerm H (namedTerm 0 ty name) arg amount cutoff position raised expected)) ∧
    D B Γ (cancellationTerm H (rawCons (numeral 3) (rawCons ty z)) arg amount cutoff position raised expected)

def MatrixGapCancellationRejectedTerm : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw arg amount cutoff position raised expected : OTerm α),
    (∀ bound : Program 3, MatrixNoTermHeader bound B Γ raw) →
    D B Γ (cancellationTerm H raw arg amount cutoff position raised expected)

def MatrixGapCancellationRejectedArgs : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw arg amount cutoff position raised expected : OTerm α),
    D B Γ (unary cellGood z raw) →
    D B Γ (cancellationArgs H raw arg amount cutoff position raised expected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationLeafTargetsV1
