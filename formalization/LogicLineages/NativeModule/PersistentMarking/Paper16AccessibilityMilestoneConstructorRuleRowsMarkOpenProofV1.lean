module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof

/-! Constructor mark/lower reports in the original arithmetic calculus.
Frozen target SHA-256 624f76c779d14626594fb57a15c08c4f585e294bce1612072c6a5156b6b710eb. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkOpenProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchElim)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open NumberedWindowInternalSparseRawFunctionFrame (sameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headTest)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (tagReject)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem ctorHeadFront (leaves : Nat → Program 3) (tag : Nat) (small : tag < 6)
    (q w r : OTerm α) (head : Nat) (which : head = 4 ∨ head = 5)
    (headed : D B Γ (unary cellHead (numeral head) q))
    (held : D B Γ (bit (headFrontLeaf leaves tag) ![q,w,r])) :
    D B Γ (bit (leaves tag) ![q,w,r]) := by
  let xs : Fin 3 → OTerm α := ![q,w,r]
  let bad := constantZero 3
  have ne1 : head ≠ 1 := by rcases which with rfl | rfl <;> decide
  have ne2 : head ≠ 2 := by rcases which with rfl | rfl <;> decide
  have no1 : D B Γ (programGraph (headTest 1) z xs) :=
    onTape (.composition equalityTest ![cellHead,literal 1 1]) 0 z xs
      (tagReject cellHead head 1 ne1 q headed)
  have no2 : D B Γ (programGraph (headTest 2) z xs) :=
    onTape (.composition equalityTest ![cellHead,literal 1 2]) 0 z xs
      (tagReject cellHead head 2 ne2 q headed)
  have inner := zeroBranchElim (headTest 1) (branch (headTest 2) (leaves tag) bad) bad
    (suc z) xs no1 (by simpa only [headFrontLeaf, if_pos small, xs, bad] using held)
  exact zeroBranchElim (headTest 2) (leaves tag) bad (suc z) xs no2 inner

theorem exact_OpenMarkLowerFront : OpenMarkLowerFront := by
  intro leaves B α Γ q w r head which headed xs
  constructor
  · intro h
    have leaf := ctorHeadFront (labelFrontLeaf leaves) 0 (by decide) q w r head which headed h
    have raw := conjunctionRecover (leaves 0) markChecks xs
      (by simpa only [labelFrontLeaf, if_pos rfl, ite_true, xs] using leaf)
    have m₀ := conjunctionRecover markSource _ xs (andR raw)
    have m₁ := conjunctionRecover numberedTarget _ xs (andR m₀)
    have m₂ := conjunctionRecover (sameSlot 0) _ xs (andR m₁)
    have m₃ := conjunctionRecover markBase _ xs (andR m₂)
    have m₄ := conjunctionRecover markLabel markExtras xs (andR m₃)
    exact ⟨andL raw, andL m₀, andL m₁, andL m₂, andL m₃, andL m₄, andR m₄⟩
  · intro h
    have leaf := ctorHeadFront (labelFrontLeaf leaves) 1 (by decide) q w r head which headed h
    have raw := conjunctionRecover (leaves 1) lowerChecks xs
      (by simpa only [labelFrontLeaf, if_neg (by decide : (1 : Nat) ≠ 0), if_pos rfl, ite_true, xs] using leaf)
    have m₀ := conjunctionRecover numberedSource _ xs (andR raw)
    have m₁ := conjunctionRecover numberedTarget _ xs (andR m₀)
    have m₂ := conjunctionRecover (sameSlot 0) _ xs (andR m₁)
    have m₃ := conjunctionRecover (sameSlot 1) _ xs (andR m₂)
    have m₄ := conjunctionRecover (sameSlot 3) _ xs (andR m₃)
    have m₅ := conjunctionRecover (sameSlot 4) lowerLabel xs (andR m₄)
    exact ⟨andL raw, andL m₀, andL m₁, andL m₂, andL m₃, andL m₄, andL m₅, andR m₅⟩

#print axioms exact_OpenMarkLowerFront

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkOpenProofV1
