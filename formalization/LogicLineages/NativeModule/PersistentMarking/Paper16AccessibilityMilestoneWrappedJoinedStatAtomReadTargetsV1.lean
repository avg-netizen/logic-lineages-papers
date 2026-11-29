module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1

/-! Literal endpoint shapes and unchanged fields of the accepted terminal
Mark or Lower atoms, retaining the same two original physical nodes. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)

def OpenStatTerminalAtoms : Prop :=
  ∀ (Decl : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q r : OTerm α) (goal : Formula α),
    D B Γ (statTerminalPair Decl q r) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head stored stamp bs : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (markInput head bs)) →
      D B Δ (eqn (r.relabel j) (labelOutput head stored stamp bs z)) →
      D B Δ (unary Decl stored head) → D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head stored low high bs es : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (labelOutput head stored high bs es)) →
      D B Δ (eqn (r.relabel j) (labelOutput head stored low bs es)) →
      D B Δ (ltF low high) → D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomReadTargetsV1
