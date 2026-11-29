module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNamedLeavesTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationConstructorsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverNumberedLayerTargets (numberedTerm)
open NumberedWindowInternalCoverNamedLeavesTargets (namedTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1

def MatrixGapCancellationCons : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head tail arg amount cutoff position raised expected : OTerm α),
    let raw := rawCons head tail
    D B Γ (cancellationBelowRaw H raw) →
    D B Γ (cancellationArgs H raw arg amount cutoff position raised expected)

def MatrixGapCancellationOrdinary : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head args arg amount cutoff position raised expected : OTerm α),
    let raw := namedTerm 4 head args
    D B Γ (cancellationBelowRaw H raw) →
    D B Γ (cancellationTerm H raw arg amount cutoff position raised expected)

def MatrixGapCancellationNumbered : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (head ty ident left right arg amount cutoff position raised expected : OTerm α),
    let raw := numberedTerm head ty ident left right
    D B Γ (cancellationBelowRaw H raw) →
    D B Γ (cancellationTerm H raw arg amount cutoff position raised expected)

def MatrixGapCancellationApplication : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dom cod fn parameter arg amount cutoff position raised expected : OTerm α),
    let raw := auxiliaryTerm dom cod fn parameter
    D B Γ (cancellationBelowRaw H raw) →
    D B Γ (cancellationTerm H raw arg amount cutoff position raised expected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationConstructorsTargetsV1
