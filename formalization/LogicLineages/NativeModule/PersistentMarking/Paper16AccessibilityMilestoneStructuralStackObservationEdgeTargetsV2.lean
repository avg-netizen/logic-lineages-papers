module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLeastObservationTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1

/-! One physical frame-image edge and the exact closed observation. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackObservationEdgeTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseDirectedSeen (acceptEdge)
open NumberedWindowInternalSparseRoundObservationTargets (closed observed)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackLeastObservationTargetsV2 (frameImageObservation)

def OpenObservationEdgeClosure : Prop :=
  ∀ (E : Program 4) (M : Program 5) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty dst result env value : OTerm α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (q r : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (acceptEdge E (ctx.relabel j) (ty.relabel j) q r)) →
      Nonempty (Derivation B Δ (observed M (ctx.relabel j) (dst.relabel j) (result.relabel j)
        (env.relabel j) q (value.relabel j))) →
      Nonempty (Derivation B Δ (observed M (ctx.relabel j) (dst.relabel j) (result.relabel j)
        (env.relabel j) r (value.relabel j)))) →
    Nonempty (Derivation B Γ (closed E M ctx ty dst result env value))

def FrameImageObservationRead : Prop :=
  ∀ (L : Program 3) (seed : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dst result env q transformed value : OTerm α),
    G B Γ seed transformed ![env,q] →
    (Nonempty (Derivation B Γ (observed (frameImageObservation L seed) ctx dst result env q value)) ↔
      G B Γ L value ![dst,result,transformed])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackObservationEdgeTargetsV2

