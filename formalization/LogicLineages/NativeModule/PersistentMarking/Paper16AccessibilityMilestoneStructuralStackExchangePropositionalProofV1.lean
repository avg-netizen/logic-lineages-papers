module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalBetaTotalityProof

/-! Original disjunction introductions and map.
Frozen target SHA-256 `7c90847910a15ccc409fefa9ca6ad4c5ca3e3aa62b37b753f3405291b302d25a`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalBetaTotalityProof (addHyp disjunctionElimination)
open Paper16AccessibilityMilestoneStructuralStackExchangePropositionalTargetsV1

theorem exact_ExchangeDisjunctionLeft : ExchangeDisjunctionLeft := by
  intro B α Γ p q h
  obtain ⟨h⟩ := h
  exact ⟨.implicationIntroduction (.explosion
    (.implicationElimination (.hypothesis List.mem_cons_self) (addHyp h p.not)))⟩

theorem exact_ExchangeDisjunctionRight : ExchangeDisjunctionRight := by
  intro B α Γ p q h
  exact h.map (fun d => .implicationIntroduction (addHyp d p.not))

theorem exact_ExchangeDisjunctionMap : ExchangeDisjunctionMap := by
  intro B α Γ p q r s first second h
  obtain ⟨w⟩ := h
  obtain ⟨a⟩ := exact_ExchangeDisjunctionLeft B α (p::Γ) r s first
  obtain ⟨b⟩ := exact_ExchangeDisjunctionRight B α (q::Γ) r s second
  exact ⟨disjunctionElimination w (.implicationIntroduction a) (.implicationIntroduction b)⟩

#print axioms exact_ExchangeDisjunctionLeft
#print axioms exact_ExchangeDisjunctionRight
#print axioms exact_ExchangeDisjunctionMap

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePropositionalProofV1
