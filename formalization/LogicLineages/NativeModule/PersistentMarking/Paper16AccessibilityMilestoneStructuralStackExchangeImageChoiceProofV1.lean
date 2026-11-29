module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeInductionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof

/-! Choose both original finite matrix reports in one object-proof continuation. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageChoiceProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
  (matrixColumnReportRename exact_MatrixColumnReports)
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1 (D)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageFork)

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_ExchangeChooseMatrixPair (terms : Bool) (bound : Program 3)
    (input depth left right : OTerm α) (goal : Formula α)
    (ready : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (l r : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport terms bound (input.relabel j) (depth.relabel j) (left.relabel j) l) →
      D B Δ (matrixColumnReport terms bound (input.relabel j) (depth.relabel j) (right.relabel j) r) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply exact_MatrixColumnReports terms bound B α Γ input depth left goal
  intro β j Δ l keep ml
  apply exact_MatrixColumnReports terms bound B β Δ (input.relabel j) (depth.relabel j)
    (right.relabel j) (goal.relabel j)
  intro γ k Θ r stay mr
  let m := k ∘ j
  have all : ∀ p ∈ Γ, p.relabel m ∈ Θ := by
    intro p hp
    exact (formulaRelabelComposition j k p) ▸ stay (p.relabel j) (keep p hp)
  have lRun := exchangeImageFork k Θ stay ml
  simp only [matrixColumnReportRename, Term.relabel_relabel] at lRun
  have rRun : D B Θ (matrixColumnReport terms bound (input.relabel m) (depth.relabel m) (right.relabel m) r) := by
    simpa only [m, Term.relabel_relabel] using mr
  rw [formulaRelabelComposition]
  exact ready γ m Θ (l.relabel k) r all lRun rRun

#print axioms exact_ExchangeChooseMatrixPair

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageChoiceProofV1
