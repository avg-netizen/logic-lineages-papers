module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1

/-! Open the actual typed context check into its parser and type fold. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldParser (parser)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedContextTargetsV1 (typedContextGuard contextTypeFold)

def TypedContextGuardCases : Prop :=
  ∀ (TV : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx : OTerm α) (goal : Formula α),
    G B Γ (typedContextGuard TV) (suc z) ![ctx] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (parsed : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      G B Δ parser (suc parsed) ![ctx.relabel j] →
      G B Δ (contextTypeFold TV) (suc z) ![parsed] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedContextCasesTargetsV1
