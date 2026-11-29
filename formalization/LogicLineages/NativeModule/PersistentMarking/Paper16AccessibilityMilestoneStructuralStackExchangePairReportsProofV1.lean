module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePairReportsTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralTypedMemoChildClosedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! The selected original column and its actual stage observation agree in both directions.
Frozen target SHA-256 `cb5429cabc2f08eda30d2044eccfb6d61f735b892eeb67afb55fb51278f6b565`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePairReportsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique outputTransport)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalLessThan (constantOne)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm addSucc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralTypedMemoChildClosedProof (typedPairRename)
open NumberedWindowInternalSparseFieldParser (scratchTable)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename quadInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackExchangeMemoTargetsV2
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeOpenMemoProofV1
  (exact_OpenExchangeRankColumns exact_OpenExchangeRowProjection)
open Paper16AccessibilityMilestoneStructuralStackExchangePairReportsTargetsV2

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_ExchangePredecessorReport : ExchangePredecessorReport := by
  intro B α Γ tag body b
  let a := rawCons tag body
  let s := OrdinaryArithmetic.addTerm a b
  exact ⟨symm (addSucc (OrdinaryArithmetic.mulTerm s s) (pairTerm tag body))⟩

private theorem stageRows (H : Program 2) (Dec : Program 1) (Bag : Program 2)
    (prior old : OTerm α) (goal : Formula α)
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (h t : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      G B Δ (exchangeTermStage H Dec Bag) h ![prior.relabel j,old.relabel j,z,z] →
      G B Δ exchangeArgsStage t ![prior.relabel j,old.relabel j,z,z] →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  apply programCases (exchangeTermStage H Dec Bag) ![prior,old,z,z] goal
  intro β j Δ h keep left
  simp only [quadInputsRename,zRelabel] at left
  apply programCases exchangeArgsStage ![prior.relabel j,old.relabel j,z,z] (goal.relabel j)
  intro γ k Ξ t stay right
  let f := k ∘ j
  have retain (p : Formula α) (hp : p ∈ Γ) : p.relabel f ∈ Ξ := by
    rw [show f = k ∘ j from rfl,← formulaRelabelComposition]
    exact stay _ (keep p hp)
  rw [formulaRelabelComposition]
  have localRow := renameInto left k Ξ stay
  simp only [programRename,quadInputsRename,zRelabel,Term.relabel_relabel] at localRow
  simp only [quadInputsRename,zRelabel,Term.relabel_relabel] at right
  exact use γ f Ξ (h.relabel k) t retain localRow right

theorem exact_OpenExchangeStageProjection : OpenExchangeStageProjection := by
  intro terms H Dec Bag B α Γ a b prior old value key table
  let stage := exchangeStepColumn terms H Dec Bag
  let projected := exchangeProjection terms H Dec Bag
  have paired (goal : Formula α)
      (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n : OTerm β),
        (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        G B Δ stage n ![prior.relabel j,old.relabel j,z,z] →
        G B Δ projected n ![a.relabel j,b.relabel j] →
        D B Δ (goal.relabel j)) :
      D B Γ goal := by
    apply stageRows H Dec Bag prior old goal
    intro β j Δ h t keep head tail
    have row := renameInto table j Δ keep
    simp only [programRename,tripleInputsRename,zRelabel] at row
    have same := renameInto key j Δ keep
    simp only [eqnRelabel,sucRelabel,typedPairRename] at same
    have seen := exact_OpenExchangeRankColumns H Dec Bag B β Δ (a.relabel j) (b.relabel j)
      (prior.relabel j) (old.relabel j) h t same row head tail
    have selected := exact_OpenExchangeRowProjection terms H Dec Bag B β Δ (a.relabel j) (b.relabel j) h t seen
    cases terms
    · exact use β j Δ t keep tail selected
    · exact use β j Δ h keep head selected
  constructor
  · intro held
    apply paired (programGraph stage value ![prior,old,z,z])
    intro β j Δ n keep branch projection
    simp only [programRename,quadInputsRename,zRelabel]
    have original := renameInto held j Δ keep
    simp only [programRename,binaryInputsRename] at original
    have matching := valueUnique projected n (value.relabel j) ![a.relabel j,b.relabel j] projection original
    exact outputTransport stage n (value.relabel j) ![prior.relabel j,old.relabel j,z,z] matching branch
  · intro held
    apply paired (programGraph projected value ![a,b])
    intro β j Δ n keep branch projection
    simp only [programRename,binaryInputsRename]
    have original := renameInto held j Δ keep
    simp only [programRename,quadInputsRename,zRelabel] at original
    have matching := valueUnique stage n (value.relabel j) ![prior.relabel j,old.relabel j,z,z] branch original
    exact outputTransport projected n (value.relabel j) ![a.relabel j,b.relabel j] matching projection

#print axioms exact_ExchangePredecessorReport
#print axioms exact_OpenExchangeStageProjection

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangePairReportsProofV1
