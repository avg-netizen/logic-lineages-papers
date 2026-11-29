module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixTermReportTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1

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
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationTargetsV2 (cancellationBelowRaw)

/-- The same physical two-column matrix. True selects its
successor-packed term output; false selects its raw argument list. -/
def matrixColumnReport {α : Type} (term : Bool) (bound : Program 3) (input depth raw out : OTerm α) :
    Formula α :=
  if term then programGraph (singletonMatrixValue bound) (suc out) ![input,depth,raw]
  else programGraph (matrixArgumentValue bound) out ![input,depth,raw]

def MatrixColumnReports : Prop :=
  ∀ (term : Bool) (bound : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (input depth raw : OTerm α) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport term bound (input.relabel j) (depth.relabel j) (raw.relabel j) out) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

/-- The source child is smaller than the current raw code. Its two
actual shifts and the corresponding singleton graph stay in the
same continuation context. -/
def MatrixCancellationChild : Prop :=
  ∀ (term : Bool) (H : Program 2) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw child arg amount cutoff : OTerm α) (goal : Formula α),
    D B Γ (ltF child raw) →
    D B Γ (cancellationBelowRaw H raw) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (raised expected : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport term matrixShiftBound (suc (amount.relabel j)) (cutoff.relabel j)
        (child.relabel j) raised) →
      D B Δ (matrixColumnReport term matrixShiftBound (amount.relabel j) (cutoff.relabel j)
        (child.relabel j) expected) →
      D B Δ (matrixColumnReport term (boundInstance H) (arg.relabel j)
        (OrdinaryArithmetic.addTerm (amount.relabel j) (cutoff.relabel j)) raised expected) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

/-- Compare the constructed parent reports with the original observed
shifts using original-calculus functionality. -/
def MatrixCancellationParent : Prop :=
  ∀ (term : Bool) (H : Program 2) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw arg amount cutoff hi lo raised expected : OTerm α),
    D B Γ (matrixColumnReport term matrixShiftBound (suc amount) cutoff raw hi) →
    D B Γ (matrixColumnReport term matrixShiftBound amount cutoff raw lo) →
    D B Γ (matrixColumnReport term (boundInstance H) arg (OrdinaryArithmetic.addTerm amount cutoff) hi lo) →
    D B Γ (matrixColumnReport term matrixShiftBound (suc amount) cutoff raw raised) →
    D B Γ (matrixColumnReport term matrixShiftBound amount cutoff raw expected) →
    D B Γ (matrixColumnReport term (boundInstance H) arg
      (OrdinaryArithmetic.addTerm amount cutoff) raised expected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
