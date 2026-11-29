module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
/-! Joint genuine matrix reports for a finite family of actual queries. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixQueryFamilyTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
def OpenMatrixQueryFamily : Prop :=
  ∀ (n : Nat) (kind : Fin n → Bool) (M : Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (input depth : OTerm α) (source : Fin n → OTerm α)
    (goal : Formula α),
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (out : Fin n → OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      (∀ i, D B Δ (matrixColumnReport (kind i) M (input.relabel j) (depth.relabel j)
        ((source i).relabel j) (out i))) → D B Δ (goal.relabel j)) → D B Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixQueryFamilyTargetsV1
