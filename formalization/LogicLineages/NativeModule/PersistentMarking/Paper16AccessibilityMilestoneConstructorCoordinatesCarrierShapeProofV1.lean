module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesCarrierShapeTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldCellSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesCarrierShapeProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.SourcePresentation
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalControlGraphSupportProof (valueUnique)
open ID1Completion.InternalEqualityTestProof (rejectForwardOrder rejectBackwardOrder)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalRecursionGraphExtensionSupportProof (successorOrder)
open ID1Completion.InternalTagArithmeticSyntaxProof (z suc eqn zRelabel sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm sucNeZeroApply)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalCoverSelectedValidityTargets (layout header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalNeutralFactsTargets (atom)
open NumberedWindowInternalSparseFieldCellSyntaxProof (moveUnary)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody makeUnary unaryRename)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead ordinaryHeader numberedHeader)
open Paper16AccessibilityMilestoneConstructorCoordinatesCarrierShapeTargetsV1

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem numeralLess (a b : Nat) (less : a < b) :
    Nonempty (Derivation B Γ (ltF (numeral a : OTerm α) (numeral b))) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b => exact zeroBelowSuccessor (numeral b)
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b => exact successorOrder (numeral a) (numeral b) (ih b (Nat.lt_of_succ_lt_succ less))

private theorem differentHeader (tag claimed arity : Nat) (ne : tag ≠ claimed)
    (fields : List (OTerm α)) (x raw : OTerm α)
    (read : Nonempty (Derivation B Γ (unary rawLeast raw x)))
    (packed : Nonempty (Derivation B Γ (eqn raw (rawCons (numeral tag) (packedBody fields))))) :
    Nonempty (Derivation B Γ (unary
      (NumberedWindowInternalSparsePathEnvelope.applyUnary (header claimed arity) rawLeast) z x)) := by
  let key := rawCons (numeral tag) (packedBody fields)
  have miss : Nonempty (Derivation B Γ (unary (header claimed arity) z key)) := by
    rcases Nat.lt_or_gt_of_ne ne with before | after
    · exact nodeTagReject claimed arity (numeral tag) fields
        (rejectForwardOrder (numeral tag) (numeral claimed) (numeralLess tag claimed before))
    · exact nodeTagReject claimed arity (numeral tag) fields
        (rejectBackwardOrder (numeral tag) (numeral claimed) (numeralLess claimed tag after))
  exact makeUnary (header claimed arity) rawLeast z x raw
    (moveUnary (header claimed arity) z key raw (packed.map symm) miss) read

private theorem fieldsTwo {α : Type} (xs : List α) (length : xs.length = 2) :
    ∃ x y, xs = [x,y] := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ <;> simp_all

private theorem fieldsFive {α : Type} (xs : List α) (length : xs.length = 5) :
    ∃ a b c d e, xs = [a,b,c,d,e] := by
  rcases xs with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,tail⟩⟩⟩⟩⟩⟩ <;> simp_all

theorem exact_ConstructorCarrierShape : ConstructorCarrierShape := by
  intro S K W A Q c shapes α Γ x goal carrier head use
  apply shapes α Γ x goal carrier
  intro tag arity listed β j Δ ctx ty raw fields keep address _ _ _ length _ packed
  let B := sourceBody A.presentation c
  let X := x.relabel j
  obtain ⟨report⟩ := address
  have read : Nonempty (Derivation B Δ (unary rawLeast raw X)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight (Derivation.conjunctionRight report))⟩
  by_cases ordinary : tag = 4
  · subst tag
    have arityEq : arity = 2 := by simpa [layout] using listed
    obtain ⟨f,b,rfl⟩ := fieldsTwo fields (length.trans arityEq)
    exact use β j Δ raw keep read (Or.inl ⟨f,b,packed⟩)
  · by_cases numbered : tag = 5
    · subst tag
      have arityEq : arity = 5 := by simpa [layout] using listed
      obtain ⟨f,t,k,b,e,rfl⟩ := fieldsFive fields (length.trans arityEq)
      exact use β j Δ raw keep read (Or.inr ⟨f,t,k,b,e,packed⟩)
    · have no : Nonempty (Derivation B Δ (unary numberedHeader z X)) :=
        differentHeader tag 5 5 numbered fields X raw read packed
      have alsoNo : Nonempty (Derivation B Δ (unary ordinaryHeader z X)) :=
        differentHeader tag 4 2 ordinary fields X raw read packed
      have tested := renameInto head j Δ keep
      change Nonempty (Derivation B Δ ((unary constructorHead (suc z) x).relabel j)) at tested
      rw [unaryRename,sucRelabel,zRelabel] at tested
      have impossible := zeroBranchElim numberedHeader ordinaryHeader (literal 1 1)
        (suc z) ![X] no tested
      obtain ⟨bad⟩ := valueUnique ordinaryHeader (suc z) z ![X] impossible alsoNo
      exact ⟨Derivation.explosion (sucNeZeroApply bad)⟩

#print axioms exact_ConstructorCarrierShape

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesCarrierShapeProofV1
