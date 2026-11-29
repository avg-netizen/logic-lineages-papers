module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRetapeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationTargetsV1

/-- Physical constructor bytes are obtained by original arithmetic
equality. The bound and both cancellation predicates transport along
that equality in the corresponding directions. -/
def MatrixGapCancellationRetape : Prop :=
  ∀ (H : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (raw shape arg amount cutoff position raised expected : OTerm α),
    D B Γ (eqn raw shape) →
    (D B Γ (cancellationBelowRaw H raw) → D B Γ (cancellationBelowRaw H shape)) ∧
    (D B Γ (cancellationTerm H shape arg amount cutoff position raised expected) →
      D B Γ (cancellationTerm H raw arg amount cutoff position raised expected)) ∧
    (D B Γ (cancellationArgs H shape arg amount cutoff position raised expected) →
      D B Γ (cancellationArgs H raw arg amount cutoff position raised expected))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixGapCancellationRetapeTargetsV1
