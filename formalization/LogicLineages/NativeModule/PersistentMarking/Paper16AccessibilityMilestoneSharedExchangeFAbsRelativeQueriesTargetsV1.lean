module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1

/-! The finite FAbs column family reads separate physical tapes in one relative scope. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenFAbsRelativeQueries : Prop :=
  ∀ (m n : Nat) (P : Fin n → Program m) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin n → Fin m → OTerm α) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : Fin n → OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      (∀ i, G B Δ (P i) (out i) (fun k => (xs i k).relabel j)) → D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesTargetsV1
