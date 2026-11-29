module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSlotBoundsTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunLiftOwnProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSlotBoundsProofV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight strictTrans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparseRawRunLiftOwnProof (headLess tailLess)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleContextSlotBoundsTargetsV1

private theorem fieldBelow {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}
    (field : OTerm α) (fields : List (OTerm α)) (member : field ∈ fields) :
    D B Γ (ltF field (packedBody fields)) := by
  induction fields with
  | nil => exact False.elim (List.not_mem_nil member)
  | cons h rest ih =>
    rcases List.mem_cons.mp member with same | next
    · subst h
      exact headLess field (packedBody rest)
    · exact strictTrans field (packedBody rest) (rawCons h (packedBody rest)) (ih next)
        (tailLess h (packedBody rest))

theorem exact_OpenContextSlotRawBound : OpenContextSlotRawBound := by
  intro B α Γ numbered extra raw head written stamp fixed moving cap shape parentCap
  let tag := if numbered then 5 else 4
  let fields := if numbered then
    if extra then [head,written,stamp,fixed,moving] else [head,written,stamp,moving,fixed]
    else [head,moving]
  have member : moving ∈ fields := by cases numbered <;> cases extra <;> simp [fields]
  have inner := fieldBelow (B := B) (Γ := Γ) moving fields member
  have below : D B Γ (ltF moving (slotParent numbered extra head written stamp fixed moving)) := by
    have result := strictTrans moving (packedBody fields) (rawCons (numeral tag) (packedBody fields))
      inner (tailLess (numeral tag) (packedBody fields))
    cases numbered <;> cases extra <;> exact result
  obtain ⟨equal⟩ := shape
  obtain ⟨bounded⟩ := below
  have actual : D B Γ (ltF moving raw) := ⟨orderRight moving (symm equal) bounded⟩
  exact ⟨actual,strictTrans moving raw cap actual parentCap⟩

#print axioms exact_OpenContextSlotRawBound
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSlotBoundsProofV1
