module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeBranchTargetsV1

/-! Introduce and map literal object-level alternatives in the original calculus. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def ExchangeDisjunctionLeft : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (p q : Formula α),
    D B Γ p → D B Γ (p ⊔ q)

def ExchangeDisjunctionRight : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (p q : Formula α),
    D B Γ q → D B Γ (p ⊔ q)

def ExchangeDisjunctionMap : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (p q r s : Formula α),
    D B (p :: Γ) r → D B (q :: Γ) s →
    D B Γ (p ⊔ q) → D B Γ (r ⊔ s)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalTargetsV1
