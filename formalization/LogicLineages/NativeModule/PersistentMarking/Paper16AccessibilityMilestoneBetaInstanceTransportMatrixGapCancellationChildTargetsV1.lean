module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationChildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (boundInstance)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonMatrixTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixEmptyArgsTargetsV1 (matrixArgumentValue)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixShiftTargetsV2 (matrixShiftBound)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1 (cancellationBelowRaw gapBounds)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

/-- The source child is smaller than the current raw code. Its two
actual shifts and the corresponding singleton graph stay in the
same continuation context. -/
def MatrixGapCancellationChild : Prop :=
  ∀ (term : Bool) (H : Program 2) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw child arg amount cutoff position : OTerm α) (goal : Formula α),
    D B Γ (ltF child raw) →
    D B Γ (cancellationBelowRaw H raw) →
    D B Γ (gapBounds amount cutoff position) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (raised expected : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport term matrixShiftBound (suc (amount.relabel j)) (cutoff.relabel j)
        (child.relabel j) raised) →
      D B Δ (matrixColumnReport term matrixShiftBound (amount.relabel j) (cutoff.relabel j)
        (child.relabel j) expected) →
      D B Δ (matrixColumnReport term (boundInstance H) (arg.relabel j)
        (position.relabel j) raised expected) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

/-- Compare the constructed parent reports with the original observed
shifts using original-calculus functionality. -/
def MatrixGapCancellationParent : Prop :=
  ∀ (term : Bool) (H : Program 2) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw arg amount cutoff position hi lo raised expected : OTerm α),
    D B Γ (matrixColumnReport term matrixShiftBound (suc amount) cutoff raw hi) →
    D B Γ (matrixColumnReport term matrixShiftBound amount cutoff raw lo) →
    D B Γ (matrixColumnReport term (boundInstance H) arg position hi lo) →
    D B Γ (matrixColumnReport term matrixShiftBound (suc amount) cutoff raw raised) →
    D B Γ (matrixColumnReport term matrixShiftBound amount cutoff raw expected) →
    D B Γ (matrixColumnReport term (boundInstance H) arg
      position raised expected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationChildTargetsV1
