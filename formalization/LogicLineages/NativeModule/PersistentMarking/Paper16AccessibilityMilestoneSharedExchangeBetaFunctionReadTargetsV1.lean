module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1

/-! Read the actual installed beta call and its least from a positive
guarded result, with the real physical lambda body field already known. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRoundObservationTargets (observed)
open Paper16AccessibilityMilestoneSharedExchangeBetaFunctionTargetsV1 (guardedLambdaBetaObserver)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)

def OpenPositiveLambdaBetaBodyReports : Prop :=
  ∀ (U : Program 2) (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom cod arg f body selected : OTerm α) (goal : Formula α),
    D B Γ (unary (field 1) body f) →
    D B Γ (observed (guardedLambdaBetaObserver U L) ctx dom cod arg f (suc selected)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      G B Δ U (suc image) ![arg.relabel j,body.relabel j] →
      G B Δ L (suc (selected.relabel j)) ![ctx.relabel j,cod.relabel j,image] →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaFunctionReadTargetsV1
