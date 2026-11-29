module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackContextParserTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof

/-! A successful joined window gives actual parser reports for its context and any binder extension. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedContextTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralJoinedAuxiliaryWindowProof (joinedAuxiliaryWindow)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparsePassWindowTargets (windowAt)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowScalarAlgorithm (Settings)

def SelectedWindowContext : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw : OTerm α) (goal : Formula α),
    let Q := joinedAuxiliaryWindow s base T V TV M
    Nonempty (Derivation B Γ (windowAt Q ctx ty raw)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (parsed : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (unary parser (suc parsed) (ctx.relabel j))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def SelectedWindowContextExtension : Prop :=
  ∀ (s : Settings) (base : Program 2) (T V TV M : Program 1)
    (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (ctx ty raw binder : OTerm α) (goal : Formula α),
    let Q := joinedAuxiliaryWindow s base T V TV M
    Nonempty (Derivation B Γ (windowAt Q ctx ty raw)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (parsed extended : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (unary parser (suc parsed) (ctx.relabel j))) →
      Nonempty (Derivation B Δ (unary parser (suc extended) (rawCons (binder.relabel j) (ctx.relabel j)))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackSelectedContextTargetsV2
