module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPackedLeastOnProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundObservationTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportObserverTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalSparseRoundObservationTargets (source observed)

/-- Transport an original five-coordinate observation through the actual
directed rounds of an arbitrary installed exchange program. The binder
types and the open argument remain unchanged in the observation tape. -/
def ParametricLeastObservation : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings) (M : Program 5)
    (body : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty dom cod arg seed selected value : OTerm α),
    Nonempty (Derivation body Γ (source E M ctx ty dom cod arg seed value)) →
    Nonempty (Derivation body Γ (leastOnGraph C E s ctx ty seed selected)) →
    Nonempty (Derivation body Γ (observed M ctx dom cod arg selected value))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportObserverTargetsV1
