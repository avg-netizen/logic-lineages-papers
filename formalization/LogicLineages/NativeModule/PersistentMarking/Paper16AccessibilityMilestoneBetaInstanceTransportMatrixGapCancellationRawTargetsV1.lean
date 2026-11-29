module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1

def matrixHeaders : List (Nat × Nat) := [(0,2),(1,2),(2,2),(3,1),(4,2),(5,5),(6,4)]

def MatrixGapCancellationFields : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (tag arity : Nat) (fields : List (OTerm α))
    (arg amount cutoff position raised expected : OTerm α),
    let raw := rawCons (numeral tag) (packedBody fields)
    (tag,arity) ∈ matrixHeaders → fields.length = arity →
    D B Γ (cancellationBelowRaw H raw) →
    D B Γ (cancellationTerm H raw arg amount cutoff position raised expected)

def MatrixGapCancellationArbitraryArgs : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw arg amount cutoff position raised expected : OTerm α),
    D B Γ (cancellationBelowRaw H raw) →
    D B Γ (cancellationArgs H raw arg amount cutoff position raised expected)

def MatrixGapCancellationArbitraryTerm : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw arg amount cutoff position raised expected : OTerm α),
    D B Γ (cancellationBelowRaw H raw) →
    D B Γ (cancellationTerm H raw arg amount cutoff position raised expected)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRawTargetsV1
