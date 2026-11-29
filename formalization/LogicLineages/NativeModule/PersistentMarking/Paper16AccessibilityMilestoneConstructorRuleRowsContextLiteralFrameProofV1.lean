module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.SourceComputabilityCompletion.OriginalRawSyntaxTransportInternalConstructorSupportProof (numeralNeApply)
open ID1Completion.SourceComputabilityCompletion.OriginalVariableDecoderEqualityProof (equalityReject)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (nodeGood applyUnary cursor field)
open NumberedWindowInternalSparsePathEnvelopeTargets (z unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (Reports packedBody)
open NumberedWindowInternalSparseRawFunctionFrame (onRaw termShape)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameFields fixedSlots)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

theorem exact_OpenLiteralFrameGuards : OpenLiteralFrameGuards := by
  intro tag arity kept B α Γ xs held
  let source := onRaw (nodeGood (literal 1 tag) arity) 0
  let target := onRaw (nodeGood (literal 1 tag) arity) 2
  obtain ⟨first⟩ := conjunctionRecover source (conjunction target (fixedSlots kept)) xs held
  obtain ⟨rest⟩ := conjunctionRecover target (fixedSlots kept) xs ⟨Derivation.conjunctionRight first⟩
  exact ⟨⟨Derivation.conjunctionLeft first⟩,⟨Derivation.conjunctionLeft rest⟩,⟨Derivation.conjunctionRight rest⟩⟩

private def atCursor (src : Program 1) : Nat → Program 1
  | 0 => src
  | n+1 => applyUnary cellTail (atCursor src n)

private theorem atCursorTail (src : Program 1) (n : Nat) :
    atCursor (applyUnary cellTail src) n = atCursor src (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [atCursor,ih]

private theorem atCursorOriginal (n : Nat) : atCursor cellTail n = cursor n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [atCursor,cursor,ih]

private theorem selectReport (raw : OTerm α) (values : List (OTerm α)) (src : Program 1)
    (n : Nat) (bound : n < values.length) (held : Reports B Γ raw src values) :
    D B Γ (unary (applyUnary cellHead (atCursor src n)) values[n] raw) := by
  induction values generalizing src n with
  | nil => exact (Nat.not_lt_zero n bound).elim
  | cons head tail ih =>
    cases n with
    | zero => exact held.1
    | succ n =>
      have less : n < tail.length := Nat.lt_of_succ_lt_succ bound
      rw [← atCursorTail src n]
      exact ih (applyUnary cellTail src) n less held.2

theorem exact_OpenLiteralFrameSlot : OpenLiteralFrameSlot := by
  intro B α Γ xs i values n bound held
  have selected := selectReport (xs i) values cellTail n bound held
  rw [atCursorOriginal] at selected
  exact onTape (field n) i values[n] xs selected

theorem exact_OpenLiteralFrameNonAux (tag : Nat) (different : tag ≠ 6)
    (raw : OTerm α) (values : List (OTerm α))
    (shape : D B Γ (eqn raw (rawCons (numeral tag) (packedBody values)))) :
    D B Γ (unary termShape z raw) := by
  let lit := rawCons (numeral tag) (packedBody values)
  have distinct : D B Γ ((eqn (numeral tag : OTerm α) (numeral 6)).not) :=
    ⟨Derivation.implicationIntroduction
      (numeralNeApply tag 6 different (Derivation.hypothesis List.mem_cons_self))⟩
  have reject := nodeTagReject 6 4 (numeral tag) values (equalityReject _ _ distinct)
  apply inputsTransport termShape z ![lit] ![raw] _ reject
  intro i
  obtain rfl := Fin.eq_zero i
  exact shape.map symm

#print axioms exact_OpenLiteralFrameGuards
#print axioms exact_OpenLiteralFrameSlot
#print axioms exact_OpenLiteralFrameNonAux
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameProofV1
