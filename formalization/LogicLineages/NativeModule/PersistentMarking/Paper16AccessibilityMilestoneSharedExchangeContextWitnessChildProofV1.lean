module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessChildTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePassWindowSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverNumberedLayerOpenDataProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target f6804bced6baf493056f56a894ec24444c9130f1103363b167822634f9c1c56f. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessChildProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel zRelabel)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePassWindowSyntaxProof (windowRename)
open Paper16AccessibilityMilestoneSharedExchangeContextFrameFuelProofV1 (exact_OpenContextChildBudget)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount)
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessChildTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionTargetsV2
open Paper16AccessibilityMilestoneSharedExchangeContextWitnessInductionProofV1
  (boundedContextBelowRename boundedContextOutputOpen exact_PreviousBoundedContextWitness)
open NumberedWindowInternalCoverNumberedLayerOpenDataProof (quintInputsRename)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)

attribute [local irreducible] programGraph

private theorem successorCountRename {α β : Type} (steps : Nat) (x : OTerm α) (j : α → β) :
    (successorCount steps x).relabel j = successorCount steps (x.relabel j) := by
  induction steps with
  | zero => rfl
  | succ steps ih => simp only [successorCount,sucRelabel,ih]

theorem exact_OpenContextWitnessChild : OpenContextWitnessChild := by
  intro steps Q raw B α Γ ctx ty a child b parent coordinate count cap goal earlier smaller qa qb accepted
    gapA gapB gapCoord outer use
  apply exact_OpenContextChildBudget steps B α Γ a b coordinate count cap goal gapA gapB gapCoord outer
  intro β j Δ n bound keep aBound bBound thirdBound space nBound report
  let v : Fin 7 → OTerm β := ![ctx.relabel j,ty.relabel j,a.relabel j,b.relabel j,n,cap.relabel j,bound]
  have aq := renameInto qa j Δ keep
  have bq := renameInto qb j Δ keep
  rw [windowRename] at aq bq
  have original := renameInto accepted j Δ keep
  simp only [programRename,quintInputsRename,sucRelabel,zRelabel] at original
  have before := renameInto earlier j Δ keep
  rw [boundedContextBelowRename] at before
  have childLess := renameInto smaller j Δ keep
  rw [orderRename] at childLess
  have held := andI aq (andI bq (andI original (andI aBound (andI bBound (andI nBound report)))))
  have repaired := exact_PreviousBoundedContextWitness Q raw (parent.relabel j) (child.relabel j) v childLess before
    (by simp only [boundedContextFacts,v]; exact held)
  apply boundedContextOutputOpen raw (ctx.relabel j) (ty.relabel j) (a.relabel j) (b.relabel j) bound
    (goal.relabel j) repaired
  intro γ k Ω fresh stay good
  let ren := k ∘ j
  have carry : ∀ p ∈ Γ, p.relabel ren ∈ Ω := by
    intro p mem
    simpa only [ren,formulaRelabelComposition] using stay _ (keep p mem)
  have index := renameInto thirdBound k Ω stay
  rw [orderRename,sucRelabel] at index
  have available := renameInto space k Ω stay
  rw [orderRename,sucRelabel,successorCountRename] at available
  have floor := renameInto report k Ω stay
  rw [programRename,binaryInputsRename] at floor
  have result := use γ ren Ω (n.relabel k) (bound.relabel k) fresh carry
    (by simpa only [ren,Term.relabel_relabel] using good)
    (by simpa only [ren,Term.relabel_relabel] using index)
    (by simpa only [ren,Term.relabel_relabel] using available)
    (by simpa only [ren,Term.relabel_relabel] using floor)
  simpa only [ren,formulaRelabelComposition] using result

#print axioms exact_OpenContextWitnessChild

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextWitnessChildProofV1
