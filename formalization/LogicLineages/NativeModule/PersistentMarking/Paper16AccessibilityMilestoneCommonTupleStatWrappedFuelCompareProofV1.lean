module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCountProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelHeadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLeastNumberProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSourceInversionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalPositiveUnfoldingSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalUnpairReverseBoundsArithmeticProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalGraphCompositionFunctionalityProof

/-! Frozen target7e25bdfea68e3ead244881d4c79a75d1fb7788f47e2346cf28e529f7ee0abed7.
Comparison uses original additive witnesses and original weak-order split. -/
public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (valueUnique programRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalOriginalOrderProof (orderCases)
open ID1Completion.InternalLeastNumberProof (actualRightSuccessorSplit)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open ID1Completion.InternalQuotientComparisonProof (equalToNext)
open ID1Completion.InternalBetaTotalityProof (disjunctionElimination)
open ID1Completion.InternalSourceInversionSupportProof (onEquality)
open ID1Completion.InternalPositiveUnfoldingSupportProof (weakenClosed)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc sucRelabel eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm refl)
open ID1Completion.InternalAdditionLawsProof (add)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (addOne)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCountProofV1 (exact_OpenStatWrappedFuelAddWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelHeadProofV1 (exact_OpenStatWrappedFuelHeadWeak)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1
attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem moveCount (n m head out : OTerm α) (equal : D B Γ (eqn n m))
    (held : D B Γ (programGraph wrappedFuelLoop out ![n,head])) :
    D B Γ (programGraph wrappedFuelLoop out ![m,head]) :=
  inputsTransport wrappedFuelLoop out ![n,head] ![m,head]
    (fun i => Fin.cases equal (Fin.cases ⟨refl _⟩ (fun noIndex => Fin.elim0 noIndex)) i) held

private theorem strictCount (n m head out bound : OTerm α) (less : D B Γ (ltF n m))
    (left : D B Γ (programGraph wrappedFuelLoop out ![n,head]))
    (right : D B Γ (programGraph wrappedFuelLoop bound ![m,head])) : D B Γ (ltF out (suc bound)) := by
  apply orderCases Γ n m (ltF out (suc bound)) less
  intro β j Δ gap keep equality
  rw [orderRename,sucRelabel]
  have l := renameInto left j Δ keep
  rw [programRename,binaryInputsRename] at l
  have r := renameInto right j Δ keep
  rw [programRename,binaryInputsRename] at r
  have moved := moveCount (m.relabel j) (add (n.relabel j) (suc gap))
    (head.relabel j) (bound.relabel j) (equality.map symm) r
  exact exact_OpenStatWrappedFuelAddWeak B β Δ (suc gap) (n.relabel j) (head.relabel j)
    (out.relabel j) (bound.relabel j) l moved

theorem exact_OpenStatWrappedFuelCountWeak : OpenStatWrappedFuelCountWeak := by
  intro B α Γ n m head out bound bounded left right
  obtain ⟨split⟩ := actualRightSuccessorSplit B α n m
  rw [onEquality] at split
  obtain ⟨bounded⟩ := bounded
  have separated := Derivation.implicationElimination (weakenClosed split Γ) bounded
  have positive : D B (ltF n m :: Γ) (ltF out (suc bound)) :=
    strictCount n m head out bound ⟨Derivation.hypothesis List.mem_cons_self⟩
      (addOne (ltF n m) left) (addOne (ltF n m) right)
  have equal : D B (eqn n m :: Γ) (ltF out (suc bound)) := by
    have moved := moveCount n m head out ⟨Derivation.hypothesis List.mem_cons_self⟩ (addOne (eqn n m) left)
    obtain ⟨eq⟩ := valueUnique wrappedFuelLoop out bound ![m,head] moved (addOne (eqn n m) right)
    exact ⟨equalToNext eq⟩
  obtain ⟨positive⟩ := positive
  obtain ⟨equal⟩ := equal
  exact ⟨disjunctionElimination separated (Derivation.implicationIntroduction positive)
    (Derivation.implicationIntroduction equal)⟩

theorem exact_OpenStatWrappedFuelBothWeak : OpenStatWrappedFuelBothWeak := by
  intro B α Γ n m h H out bound countBound headBound left right
  apply programCases wrappedFuelLoop ![n,H] (ltF out (suc bound))
  intro β j Δ middle keep computed
  rw [binaryInputsRename] at computed
  rw [orderRename,sucRelabel]
  have c := renameInto countBound j Δ keep
  rw [orderRename,sucRelabel] at c
  have h' := renameInto headBound j Δ keep
  rw [orderRename,sucRelabel] at h'
  have l := renameInto left j Δ keep
  rw [programRename,binaryInputsRename] at l
  have r := renameInto right j Δ keep
  rw [programRename,binaryInputsRename] at r
  have first := exact_OpenStatWrappedFuelHeadWeak B β Δ (n.relabel j) (h.relabel j) (H.relabel j)
    (out.relabel j) middle h' l computed
  have last := exact_OpenStatWrappedFuelCountWeak B β Δ (n.relabel j) (m.relabel j) (H.relabel j)
    middle (bound.relabel j) c computed r
  exact weakTrans (out.relabel j) middle (bound.relabel j) first last
#print axioms exact_OpenStatWrappedFuelCountWeak
#print axioms exact_OpenStatWrappedFuelBothWeak
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelCompareProofV1
