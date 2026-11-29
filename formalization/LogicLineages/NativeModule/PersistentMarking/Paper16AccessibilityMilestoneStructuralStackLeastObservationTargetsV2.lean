module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralPackedLeastOnProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRoundObservationTargets

/-! Open class transport with the actual symbolic environment and
destination carried as parameters of a physical observation program. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLeastObservationTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowInternalLiteralPackedLeastOnProof (leastOnGraph)
open NumberedWindowInternalSparseRoundObservationTargets (closed observed)

/-- Observe the selected least of the actual simultaneous raw image.
The original observation tape is [raw, source context, destination, type, environment]. -/
def frameImageObservation (L : Program 3) (seed : Program 2) : Program 5 :=
  .composition L ![.projection 2,.projection 3,
    .composition seed ![.projection 4,.projection 0] ]

def PackedLeastObservationTransfer : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings) (M : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty dst result env source target value : OTerm α),
    Nonempty (Derivation B Γ (closed E M ctx ty dst result env value)) →
    Nonempty (Derivation B Γ (observed M ctx dst result env source value)) →
    Nonempty (Derivation B Γ (leastOnGraph C E s ctx ty source target)) →
    Nonempty (Derivation B Γ (observed M ctx dst result env target value))

def PackedCommonLeastObservation : Prop :=
  ∀ (C : Program 3) (E : Program 4) (s : Settings) (M : Program 5)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty dst result env source other chosen value : OTerm α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (v : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (closed E M (ctx.relabel j) (ty.relabel j)
        (dst.relabel j) (result.relabel j) (env.relabel j) v))) →
    Nonempty (Derivation B Γ (observed M ctx dst result env source value)) →
    Nonempty (Derivation B Γ (leastOnGraph C E s ctx ty source chosen)) →
    Nonempty (Derivation B Γ (leastOnGraph C E s ctx ty other chosen)) →
    Nonempty (Derivation B Γ (observed M ctx dst result env other value))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLeastObservationTargetsV2

