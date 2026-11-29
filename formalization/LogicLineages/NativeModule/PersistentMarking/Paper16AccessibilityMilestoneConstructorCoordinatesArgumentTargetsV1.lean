module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1

/-! Elimination of the actual two-bag constructor argument predicate. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1

def ConstructorArgumentCases : Prop :=
  ∀ (i : Program 1) (L : Program 3) (types : List Nat) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (x a : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (programGraph (constructorArgument i L types) (suc z) ![x,a])) →
    (∀ (extras : Bool) (β : Type) (j : α → β) (Δ : List (Formula β)) (bag : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (unary (scratchBag i L types extras) bag (x.relabel j))) →
      Nonempty (Derivation B Δ (memberGraph bag (a.relabel j))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesArgumentTargetsV1
