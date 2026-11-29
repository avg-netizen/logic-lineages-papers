module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkRootForwardTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneVisibleFrontSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralAtomicFrameZeroProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralNeutralAtomProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunRootProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceBranchProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceNormalizationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkRootForwardProofV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceBranchProof (zeroBranchIntro successorBranchIntro)
open ID1Completion.InternalAcceptanceNormalizationProof (normalizeAccept normalizeReject)
open ID1Completion.InternalControlGraphSupportProof (compositionValue projectionValue)
open ID1Completion.InternalEqualityTest (equalityTest)
open ID1Completion.InternalEqualityTestProof (rejectBackwardOrder)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralAtomicFrameZeroProof (nodeTagReject)
open NumberedWindowInternalLiteralNeutralAtomProof (zeroBelowSuccessor)
open NumberedWindowInternalLiteralRootDispatchNumericProof (root route shapes guard)
open NumberedWindowInternalSparseFieldCell (cellHead)
open NumberedWindowInternalSparsePathEnvelope (nodeGood)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open NumberedWindowInternalSparseRawRunRootTapeProof (zeroNotOne)
open NumberedWindowInternalSparseRawRunRootProof (rootRunAccept)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkRootForwardTargetsV2
open Paper16AccessibilityMilestoneSourceFrontTargetsV2 (headFrontLeaf headTest)
open Paper16AccessibilityMilestoneVisibleFrontSupportV2 (tagReject)

attribute [local irreducible] programGraph

variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem guardAt (tag arity : Nat) (out : OTerm α) (xs : Fin 3 → OTerm α)
    (report : Nonempty (Derivation B Γ (unary (nodeGood (literal 1 tag) arity) out (xs 1)))) :
    Nonempty (Derivation B Γ (programGraph (guard tag arity) out xs)) := by
  apply compositionValue (nodeGood (literal 1 tag) arity) ![.projection 1] out xs ![xs 1] report
  intro k
  obtain rfl := Fin.eq_zero k
  exact projectionValue 1 xs

private theorem headed (i : Nat) (fields : List (OTerm α)) :
    Nonempty (Derivation B Γ (unary cellHead (numeral i)
      (rawCons (numeral i) (packedBody fields)))) := by
  obtain ⟨d⟩ := canonicalCell (body := B) (Γ := Γ) (numeral i) (packedBody fields)
  exact ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight d)⟩

private theorem headFrontAccept (leaves : Nat → Program 3) (tag h : Nat) (small : tag < 6)
    (headOne : h ≠ 1) (headTwo : h ≠ 2) (xs : Fin 3 → OTerm α)
    (headRead : Nonempty (Derivation B Γ (unary cellHead (numeral h) (xs 0))))
    (checked : Nonempty (Derivation B Γ (programGraph (leaves tag) (suc z) xs))) :
    Nonempty (Derivation B Γ (programGraph (headFrontLeaf leaves tag) (suc z) xs)) := by
  let bad := constantZero 3
  have no1 : Nonempty (Derivation B Γ (programGraph (headTest 1) z xs)) :=
    onTape _ 0 z xs (tagReject cellHead h 1 headOne (xs 0) headRead)
  have no2 : Nonempty (Derivation B Γ (programGraph (headTest 2) z xs)) :=
    onTape _ 0 z xs (tagReject cellHead h 2 headTwo (xs 0) headRead)
  rw [headFrontLeaf,if_pos small]
  exact zeroBranchIntro (headTest 1) (branch (headTest 2) (leaves tag) bad) bad
    (suc z) xs no1 (zeroBranchIntro (headTest 2) (leaves tag) bad (suc z) xs no2 checked)

theorem exact_OriginalMarkLowerRunForward : OriginalMarkLowerRunForward := by
  intro leaves other B α Γ f ty k bs es a b q r
  let front := headFrontLeaf leaves
  let next := route front shapes.tail
  let after := route front shapes.tail.tail
  constructor
  · intro accepted
    let xs : Fin 3 → OTerm α := ![q,markPayload k,a]
    have leaf := headFrontAccept leaves 0 4 (by decide) (by decide) (by decide) xs (headed 4 [f,bs]) accepted
    have shape := (packedNode (body := B) (Γ := Γ) (literal 1 0) z [k] (literalGraph 0 ![markPayload k])).1
    have check := guardAt 0 1 (suc z) xs shape
    have routeLive : Nonempty (Derivation B Γ (programGraph (root front) (suc z) xs)) :=
      successorBranchIntro (normalize (guard 0 1)) next (front 0) (suc z) z xs
        (normalizeAccept (guard 0 1) xs check) leaf
    exact rootRunAccept (root front) other q (markPayload k) a routeLive
  · intro accepted
    let xs : Fin 3 → OTerm α := ![r,lowerPayload,b]
    have leaf := headFrontAccept leaves 1 5 (by decide) (by decide) (by decide) xs
      (headed 5 [f,ty,suc k,bs,es]) accepted
    have shape := (packedNode (body := B) (Γ := Γ) (literal 1 1) (suc z) [] (literalGraph 1 ![lowerPayload])).1
    have check := guardAt 1 0 (suc z) xs shape
    have wrong := nodeTagReject (B := B) (Γ := Γ) 0 1 (suc z : OTerm α) []
      (rejectBackwardOrder (suc z) z (zeroBelowSuccessor z))
    have noMark := guardAt 0 1 z xs wrong
    have tailLive : Nonempty (Derivation B Γ (programGraph next (suc z) xs)) :=
      successorBranchIntro (normalize (guard 1 0)) after (front 1) (suc z) z xs
        (normalizeAccept (guard 1 0) xs check) leaf
    have routeLive : Nonempty (Derivation B Γ (programGraph (root front) (suc z) xs)) :=
      zeroBranchIntro (normalize (guard 0 1)) next (front 0) (suc z) xs
        (normalizeReject (guard 0 1) xs (zeroNotOne (guard 0 1) xs noMark)) tailLive
    exact rootRunAccept (root front) other r lowerPayload b routeLive

#print axioms exact_OriginalMarkLowerRunForward

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkRootForwardProofV2
