module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedAtomsTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationLeafTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelopeTargets (z rawCons unary)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixZeroRouteTargetsV1

def MatrixCancellationAtoms : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty arg amount cutoff raised expected : OTerm α),
    (∀ name : OTerm α,
      D B Γ (cancellationTerm H (namedTerm 0 ty name) arg amount cutoff raised expected)) ∧
    D B Γ (cancellationTerm H (rawCons (numeral 3) (rawCons ty z)) arg amount cutoff raised expected)

def MatrixCancellationRejectedTerm : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw arg amount cutoff raised expected : OTerm α),
    (∀ bound : Program 3, MatrixNoTermHeader bound B Γ raw) →
    D B Γ (cancellationTerm H raw arg amount cutoff raised expected)

def MatrixCancellationRejectedArgs : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw arg amount cutoff raised expected : OTerm α),
    D B Γ (unary cellGood z raw) →
    D B Γ (cancellationArgs H raw arg amount cutoff raised expected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationLeafTargetsV1
