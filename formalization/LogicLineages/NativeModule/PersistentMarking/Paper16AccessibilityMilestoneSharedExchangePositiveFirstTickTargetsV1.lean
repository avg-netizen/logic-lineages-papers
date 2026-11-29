module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFirstTickAllCasesProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralDescendingTickSupportProof

/-! A successful physical run opens only a positive root or a real
context frame with a genuine positive first tick. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangePositiveFirstTickTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralFirstTickAllCasesProof (TickAt)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseRawFunctionFrame (chosenFrame)
open NumberedWindowInternalSparseRawRun (ownRun)
open NumberedWindowInternalSparseRawTick (rootTest rootCall)

def OpenPositiveFirstTick : Prop :=
  ∀ (P F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r : OTerm α) (goal : Formula α),
    D B Γ (bit (ownRun P F) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (bit rootTest ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (bit (rootCall P) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (frame : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (programGraph chosenFrame (suc frame) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (TickAt P F z (suc frame) (q.relabel j) (w.relabel j) (r.relabel j)) →
      D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (frame : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (programGraph F (suc frame) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (TickAt P F z (suc frame) (q.relabel j) (w.relabel j) (r.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangePositiveFirstTickTargetsV1
