module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserTargets

/-! Context-parser introduction and elimination at a shared lexical frame. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)

def ParsedContextTail : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binder context present : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (parserGraph (suc present) (rawCons binder context))) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (tailResult : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (parserGraph (suc tailResult) (context.relabel j))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def ParsedContextPush : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binder context present : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (parserGraph (suc present) context)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (extendedResult : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ
        (parserGraph (suc extendedResult) (rawCons (binder.relabel j) (context.relabel j)))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserTargetsV1
