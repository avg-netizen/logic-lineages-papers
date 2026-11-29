module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeTargets

/-! Supply original finite report families together so each actual Stat
source, target, partition and count report stays in one source-body scope. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)

def OpenStatUnaryReports : Prop :=
  ∀ (n : Nat) (p : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (v : Fin n → OTerm α) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : Fin n → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      (∀ k, D B Δ (unary p (out k) ((v k).relabel j))) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenStatContextReports : Prop :=
  ∀ (n : Nat) (p : Program 2) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx : OTerm α) (v : Fin n → OTerm α) (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : Fin n → OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      (∀ k, D B Δ (programGraph p (out k) ![(v k).relabel j,ctx.relabel j])) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeTargetsV1
