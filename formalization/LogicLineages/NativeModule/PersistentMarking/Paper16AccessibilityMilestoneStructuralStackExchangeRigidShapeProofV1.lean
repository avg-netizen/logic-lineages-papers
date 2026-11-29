module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImpossibleTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalControlGraphSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSupportProof

/-! Rigid or mismatched original term shapes have a literal zero exchange branch.
Frozen target SHA-256 `83b030434062c534045daea6c9cb45c8fb314fdb5571c776640e569121a9b87e`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRigidShapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (constantZeroValue)
open ID1Completion.InternalControlGraphSupportProof (programRename valueUnique)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (sucNeZeroApply)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeTargetsV1
open Paper16AccessibilityMilestoneStructuralStackExchangeTermScopeProofV1 (exact_PackedExchangePairCases)
open Paper16AccessibilityMilestoneStructuralStackExchangeTermRouteTargetsV1 (exchangeRouteAt)
open Paper16AccessibilityMilestoneStructuralStackExchangeImpossibleTargetsV1

theorem exact_OpenExchangeTermsRejectShape : OpenExchangeTermsRejectShape := by
  intro H Dec Bag left right B α Γ fs gs miss edge
  have wrong (tag : Nat) (tags : tag ∈ [2,4,5,6]) : ¬ (left = tag ∧ right = tag) := by
    intro both
    rcases miss with different | rigid
    · exact different (both.1.trans both.2.symm)
    · exact rigid (both.1.symm ▸ tags)
  have off : exchangePartAt H Dec Bag left right = constantZero 4 := by
    simp only [exchangePartAt,exchangeRouteAt,if_neg (wrong 2 (by decide)),if_neg (wrong 4 (by decide)),
      if_neg (wrong 5 (by decide)),if_neg (wrong 6 (by decide))]
  apply exact_PackedExchangePairCases H Dec Bag left right B α Γ fs gs (suc z) ⊥
  intro β j Δ prior old keep _ _ _ _ stage
  have held := renameInto edge j Δ keep
  simp only [programRename,binaryInputsRename,sucRelabel,zRelabel] at held
  simp only [sucRelabel,zRelabel] at stage
  have branch := stage.mpr held
  rw [off] at branch
  let xs := ![prior,old,z,z]
  obtain ⟨e⟩ := valueUnique (constantZero 4) (suc z) z xs branch (constantZeroValue xs)
  exact ⟨sucNeZeroApply e⟩

#print axioms exact_OpenExchangeTermsRejectShape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeRigidShapeProofV1
