module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonInterchangeTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! The five actual arithmetic index regions of the lexical insertion square. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonIndexTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

inductive SingletonIndexRegion (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (offset binder index : OTerm α) : Prop where
  | earlier : D B Γ (ltF index binder) → D B Γ (ltF index (add offset binder)) →
      D B Γ (ltF index (suc (add offset binder))) → SingletonIndexRegion B Γ offset binder index
  | binderHit : D B Γ (eqn index binder) → SingletonIndexRegion B Γ offset binder index
  | between (pred : OTerm α) : D B Γ (ltF binder index) → D B Γ (eqn index (suc pred)) →
      D B Γ (ltF pred (add offset binder)) → D B Γ (ltF index (suc (add offset binder))) →
      SingletonIndexRegion B Γ offset binder index
  | outerHit : D B Γ (eqn index (suc (add offset binder))) → D B Γ (ltF binder (suc (add offset binder))) →
      SingletonIndexRegion B Γ offset binder index
  | later (pred prev : OTerm α) : D B Γ (ltF binder index) → D B Γ (ltF (suc (add offset binder)) index) →
      D B Γ (eqn index (suc pred)) → D B Γ (eqn pred (suc prev)) → D B Γ (ltF (add offset binder) pred) →
      D B Γ (ltF binder pred) → SingletonIndexRegion B Γ offset binder index

def OpenSingletonIndexRegion : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (offset binder index : OTerm α) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)), (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      SingletonIndexRegion B Δ (offset.relabel j) (binder.relabel j) (index.relabel j) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaSingletonIndexTargetsV2
