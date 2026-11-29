module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFieldFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunLiftOwnProof

/-! Frozen target a847a765939688bdd584e13b8e3183e8f47784faa0130763e7e0d64805b34a12. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFieldFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight rightSuccessor strictTrans strictWeakTrans)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (congSuc refl symm)
open ID1Completion.InternalUnpairArithmeticProof (leftWeakAdd)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (rightWeakAdd weakTrans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody unaryRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawRunLiftOwnProof (headLess tailLess)
open Paper16AccessibilityMilestoneSharedExchangeContextPackedFuelTargetsV1 (successorCount)
open Paper16AccessibilityMilestoneSharedExchangeContextTagOffsetProofV1
open Paper16AccessibilityMilestoneSharedExchangeContextFieldFuelTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_OpenContextSpineField : OpenContextSpineField := by
  intro B α Γ fields x present
  induction fields with
  | nil => simp at present
  | cons head tail ih =>
    obtain same | rest := List.mem_cons.mp present
    · subst head
      exact headLess x (packedBody tail)
    · exact strictTrans x (packedBody tail) (packedBody (head :: tail))
        (ih rest) (tailLess head (packedBody tail))

private theorem successorCountBound (n m : Nat) (t : OTerm α) (h : n ≤ m) :
    D B Γ (ltF (successorCount n t) (suc (successorCount m t))) := by
  induction h with
  | refl => exact ⟨equalToNext (refl _)⟩
  | @step m _ ih =>
    exact weakTrans (successorCount n t) (successorCount m t) (successorCount (m+1) t) ih
      (rightSuccessor _ _ ⟨equalToNext (refl _)⟩)

theorem exact_OpenContextSpineBudget : OpenContextSpineBudget := by
  intro tag steps B α Γ fields field raw n margin shape held large
  let t := packedBody fields
  let node := rawCons (numeral tag) t
  have raised := exact_OpenSuccessorCountWeak steps B α Γ field t held
  have span := successorCountBound (B := B) (Γ := Γ) steps (tag + tag + 1) t margin
  have upper := exact_OpenSparseTagTailOffset tag B α Γ t
  obtain ⟨bound⟩ := weakTrans _ _ node (weakTrans _ _ _ raised span) upper
  obtain ⟨same⟩ := shape
  exact weakTrans _ raw n ⟨orderRight _ (congSuc (symm same)) bound⟩ large

theorem exact_OpenContextNodeTagBound : OpenContextNodeTagBound := by
  intro tag B α Γ fields raw n shape large
  obtain ⟨small⟩ := headLess (body := B) (Γ := Γ) (numeral tag) (packedBody fields)
  obtain ⟨same⟩ := shape
  exact rightSuccessor _ _ (strictWeakTrans _ raw n ⟨orderRight _ (symm same) small⟩ large)

#print axioms exact_OpenContextSpineField
#print axioms exact_OpenContextSpineBudget
#print axioms exact_OpenContextNodeTagBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextFieldFuelProofV1
