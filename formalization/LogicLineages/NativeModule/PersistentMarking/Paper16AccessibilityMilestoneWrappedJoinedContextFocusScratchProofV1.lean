module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCarrierWindowSupportV2
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginalRawConsParserReverseProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenCellProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalControlGraphSupportProof (headTransport valueUnique programRename)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z sucRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (cancelSuc symm)
open NumberedWindowInternalDirectSourcePartitionRawGraphProof (keepThrough renameParser)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalOriginalRawConsParserReverseProof (exact_OriginalRawConsParserReverse)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparsePair (pairTerm)
open NumberedWindowInternalSparsePathEnvelopeOpenCellProof (canonicalCell)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (rawConsRename)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons)
open Paper16AccessibilityMilestoneCarrierWindowSupportV2 (inputsTransport)
open Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadProofV1 (exact_OpenContextFocusZeroParts)
open Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceProofV1 (exact_OpenContextFocusSuccessorParts)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem focusPairFields (a b x y : OTerm α)
    (same : D B Γ (eqn (rawCons a b) (rawCons x y))) :
    D B Γ (eqn a x) ∧ D B Γ (eqn b y) := by
  obtain ⟨first⟩ := canonicalCell (body := B) (Γ := Γ) a b
  obtain ⟨second⟩ := canonicalCell (body := B) (Γ := Γ) x y
  have head : D B Γ (unary cellHead a (rawCons a b)) :=
    ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight first)⟩
  have tail : D B Γ (unary cellTail b (rawCons a b)) :=
    ⟨Derivation.conjunctionRight (Derivation.conjunctionRight first)⟩
  have movedHead := headTransport cellHead a (rawCons a b) (rawCons x y) ![] same head
  have movedTail := headTransport cellTail b (rawCons a b) (rawCons x y) ![] same tail
  exact ⟨valueUnique cellHead a x ![rawCons x y] movedHead
      ⟨Derivation.conjunctionLeft (Derivation.conjunctionRight second)⟩,
    valueUnique cellTail b y ![rawCons x y] movedTail
      ⟨Derivation.conjunctionRight (Derivation.conjunctionRight second)⟩⟩

private theorem consTape (h t : OTerm α) :
    (Fin.cons h (Fin.cons t Fin.elim0) : Fin 2 → OTerm α) = ![h,t] := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem moveDenseCons (n h t h' t' : OTerm α)
    (hEq : D B Γ (eqn h h')) (tEq : D B Γ (eqn t t'))
    (held : D B Γ (consGraph n h t)) : D B Γ (consGraph n h' t') := by
  change D B Γ (programGraph consCode n (Fin.cons h' (Fin.cons t' Fin.elim0)))
  rw [consTape]
  change D B Γ (programGraph consCode n (Fin.cons h (Fin.cons t Fin.elim0))) at held
  rw [consTape] at held
  exact inputsTransport consCode n ![h,t] ![h',t']
    (fun i => Fin.cases hEq (Fin.cases tEq (fun j => Fin.elim0 j)) i) held

private theorem openBoth (left right headLeft headRight tailLeft tailRight scratchLeft scratchRight : OTerm α)
    (goal : Formula α) (leftEq : D B Γ (eqn left (rawCons headLeft tailLeft)))
    (rightEq : D B Γ (eqn right (rawCons headRight tailRight)))
    (leftRead : D B Γ (unary parser (suc scratchLeft) left))
    (rightRead : D B Γ (unary parser (suc scratchRight) right))
    (use : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (sl sr : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary parser (suc sl) (tailLeft.relabel j)) →
      D B Δ (unary parser (suc sr) (tailRight.relabel j)) →
      D B Δ (consGraph (scratchLeft.relabel j) (headLeft.relabel j) sl) →
      D B Δ (consGraph (scratchRight.relabel j) (headRight.relabel j) sr) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  have openedLeft := headTransport parser (suc scratchLeft) left (rawCons headLeft tailLeft) ![] leftEq leftRead
  have openedRight := headTransport parser (suc scratchRight) right (rawCons headRight tailRight) ![] rightEq rightRead
  apply exact_OriginalRawConsParserReverse headLeft tailLeft scratchLeft goal openedLeft
  intro β j Δ sl keep lTail lCons _
  have next := renameParser (rawCons headRight tailRight) scratchRight openedRight j Δ keep
  rw [rawConsRename] at next
  apply exact_OriginalRawConsParserReverse (headRight.relabel j) (tailRight.relabel j) (scratchRight.relabel j) _ next
  intro γ k Ω sr stay rTail rCons _
  have all := keepThrough j k keep stay
  have leftTail := renameParser (tailLeft.relabel j) sl lTail k Ω stay
  have leftCons : D B Δ (consGraph (scratchLeft.relabel j) (headLeft.relabel j) sl) := by
    simpa only [consGraph,consTape] using lCons
  have keptCons := renameInto leftCons k Ω stay
  rw [consGraphRename] at keptCons
  have rightCons : D B Ω (consGraph ((scratchRight.relabel j).relabel k) ((headRight.relabel j).relabel k) sr) := by
    simpa only [consGraph,consTape] using rCons
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Ω (sl.relabel k) sr all
    (by simpa only [Term.relabel_relabel] using leftTail)
    (by simpa only [unary,Term.relabel_relabel] using rTail)
    (by simpa only [Term.relabel_relabel] using keptCons)
    (by simpa only [Term.relabel_relabel] using rightCons)

theorem exact_OpenContextFocusScratchZero : OpenContextFocusScratchZero := by
  intro B α Γ left right a b l r goal held leftRead rightRead use
  apply exact_OpenContextFocusZeroParts B α Γ left right (pairTerm a b) goal held
  intro β j Δ x y tail keep lShape rShape pairEq
  have view : suc ((pairTerm a b).relabel j) = rawCons (a.relabel j) (b.relabel j) := by
    have renamed := rawConsRename a b j
    simpa only [rawCons,sucRelabel] using renamed
  rw [view] at pairEq
  obtain ⟨aEq,bEq⟩ := focusPairFields (a.relabel j) (b.relabel j) x y pairEq
  apply openBoth (left.relabel j) (right.relabel j) x y tail tail (l.relabel j) (r.relabel j)
    (goal.relabel j) lShape rShape (renameParser left l leftRead j Δ keep)
    (renameParser right r rightRead j Δ keep)
  intro γ k Ω sl sr stay firstTail lastTail firstCons lastCons
  have all := keepThrough j k keep stay
  have same := (valueUnique parser (suc sr) (suc sl) ![tail.relabel k] lastTail firstTail).map cancelSuc
  have movedA := renameInto (aEq.map symm) k Ω stay
  have movedB := renameInto (bEq.map symm) k Ω stay
  simp only [ID1Completion.InternalTagArithmeticSyntaxProof.eqnRelabel] at movedA movedB
  have lc := moveDenseCons ((l.relabel j).relabel k) (x.relabel k) sl ((a.relabel j).relabel k) sl
    movedA ⟨ID1Completion.InternalTagArithmeticSupportProof.refl _⟩ firstCons
  have rc := moveDenseCons ((r.relabel j).relabel k) (y.relabel k) sr ((b.relabel j).relabel k) sl
    movedB same lastCons
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Ω sl all
    (by simpa only [Term.relabel_relabel] using lc)
    (by simpa only [Term.relabel_relabel] using rc)

theorem exact_OpenContextFocusScratchSucc : OpenContextFocusScratchSucc := by
  intro B α Γ position left right a b l r goal held leftRead rightRead use
  apply exact_OpenContextFocusSuccessorParts B α Γ position left right (pairTerm a b) goal held
  intro β j Δ head leftTail rightTail keep lShape rShape child
  have view : suc ((pairTerm a b).relabel j) = rawCons (a.relabel j) (b.relabel j) := by
    have renamed := rawConsRename a b j
    simpa only [rawCons,sucRelabel] using renamed
  rw [view] at child
  apply openBoth (left.relabel j) (right.relabel j) head head leftTail rightTail (l.relabel j) (r.relabel j)
    (goal.relabel j) lShape rShape (renameParser left l leftRead j Δ keep)
    (renameParser right r rightRead j Δ keep)
  intro γ k Ω sl sr stay firstTail lastTail firstCons lastCons
  have lower := renameInto child k Ω stay
  simp only [programRename,tripleInputsRename,rawConsRename,Term.relabel_relabel] at lower
  rw [formulaRelabelComposition]
  exact use γ (k ∘ j) Ω (head.relabel k) (leftTail.relabel k) (rightTail.relabel k) sl sr
    (keepThrough j k keep stay) lower firstTail lastTail
    (by simpa only [Term.relabel_relabel] using firstCons)
    (by simpa only [Term.relabel_relabel] using lastCons)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchProofV1.exact_OpenContextFocusScratchZero
#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextFocusScratchProofV1.exact_OpenContextFocusScratchSucc
