module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

/-! Numerical preservation of the original mark/lower leaf selection.
Frozen target SHA-256 624f76c779d14626594fb57a15c08c4f585e294bce1612072c6a5156b6b710eb. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (conjunction constantZero)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorTwo exactEqualityEvaluation)
open InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowAtomicRawStepFieldProof (nodePacked codeOfNode)
open NumberedWindowFieldAlgorithm (pack packNode unpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (field cursor run nodeGood)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue nodeArity)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot sameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape atSlot sameSlotOne)
open NumberedWindowMarkRootAlgorithm
open NumberedWindowRootDispatchAlgorithm (parts fixed)
open NumberedWindowSyntaxAlgorithm (syntaxBits termNext termParts)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkTargetsV1

private theorem bothOne {k : Nat} (p q : Program k) (v : List.Vector Nat k) :
    evaluate (conjunction p q) v = 1 ↔ evaluate p v = 1 ∧ evaluate q v = 1 := by
  rw [conjunctionEvaluation]
  split <;> simp_all

private theorem equalOne (p q : Program 3) (v : List.Vector Nat 3) :
    evaluate (equalSlot p q) v = 1 ↔ evaluate p v = evaluate q v := by
  rw [equalSlot, evaluate, vectorTwo]
  change evaluate InternalEqualityTest.equalityTest (evaluate p v ::ᵥ evaluate q v ::ᵥ nil) = 1 ↔ _
  rw [exactEqualityEvaluation]
  split <;> simp_all

private theorem lessOne (v : List.Vector Nat 3) :
    evaluate lowerLabel v = 1 ↔ evaluate (frameSlot 2 2) v < evaluate (frameSlot 2 0) v := by
  rw [lowerLabel, evaluate, vectorTwo]
  change evaluate InternalLessThan.ltTest
    (evaluate (frameSlot 2 2) v ::ᵥ evaluate (frameSlot 2 0) v ::ᵥ nil) = 1 ↔ _
  rw [exactLessThanEvaluation]
  split <;> simp_all

private theorem headPacked (xs : List Nat) : run cellHead (pack xs) = xs.headD 0 := by
  cases xs with
  | nil => rfl
  | cons h t => exact (headTailOfCell (cellAt h (pack t))).1

private theorem tailPacked (xs : List Nat) : run cellTail (pack xs) = pack xs.tail := by
  cases xs with
  | nil => rfl
  | cons h t => exact (headTailOfCell (cellAt h (pack t))).2

private theorem dropTail (xs : List Nat) (i : Nat) : (xs.drop i).tail = xs.drop (i+1) := by
  induction i generalizing xs with
  | zero => cases xs <;> rfl
  | succ i ih =>
    cases xs with
    | nil => simp
    | cons h t => exact ih t

private theorem cursorPacked (tag : Nat) (xs : List Nat) (i : Nat) :
    run (cursor i) (packNode tag xs) = pack (xs.drop i) := by
  induction i with
  | zero => exact (headTailOfCell (cellAt tag (pack xs))).2
  | succ i ih => rw [cursor, applyValue, ih, tailPacked, dropTail]

private theorem fieldPacked (tag : Nat) (xs : List Nat) (i : Nat) :
    run (field i) (packNode tag xs) = (xs.drop i).headD 0 := by
  rw [field, applyValue, cursorPacked, headPacked]

private theorem headerPacked (tag : Nat) (xs : List Nat) :
    run (header tag xs.length) (packNode tag xs) = 1 :=
  (nodeArity (literal 1 tag) xs.length (packNode tag xs) tag
    (literalEvaluation 1 tag (packNode tag xs ::ᵥ nil))).2 ⟨xs, nodePacked tag xs, rfl⟩

private theorem tape0 (q w r : Nat) : (tape q w r).get 0 = q := rfl
private theorem tape1 (q w r : Nat) : (tape q w r).get 1 = w := rfl
private theorem tape2 (q w r : Nat) : (tape q w r).get 2 = r := rfl

private theorem markData (k q r : Nat) (held : mark k q r = true) :
    ∃ head base, q = packNode 4 [head,base] ∧ r = packNode 5 [head,(declaration head).1,k,base,0] := by
  unfold mark guarded at held
  simp only [Bool.and_eq_true, and_assoc] at held
  obtain ⟨source, _, moved⟩ := held
  cases raw : unpackNode q with
  | none => simp [raw] at moved
  | some row =>
    rcases row with ⟨tag, fields⟩
    simp only [raw, Option.any, markBody, Bool.and_eq_true, beq_iff_eq] at moved
    obtain ⟨rfl, target⟩ := moved
    simp only [syntaxBits, termNext, raw, Option.any] at source
    rcases fields with _ | ⟨f, _ | ⟨base, _ | ⟨extra, rest⟩⟩⟩ <;>
      simp [termParts] at source
    exact ⟨f, base, codeOfNode raw, target.symm⟩

private theorem lowerData (q r : Nat) (held : lower q r = true) :
    ∃ head ty label base extras, label ≠ 0 ∧
      q = packNode 5 [head,ty,label,base,extras] ∧
      r = packNode 5 [head,ty,label.pred,base,extras] := by
  unfold lower guarded at held
  simp only [Bool.and_eq_true, and_assoc] at held
  obtain ⟨source, _, moved⟩ := held
  cases raw : unpackNode q with
  | none => simp [raw] at moved
  | some row =>
    rcases row with ⟨tag, fields⟩
    simp only [raw, Option.any, lowerBody, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
      and_assoc] at moved
    obtain ⟨rfl, active, target⟩ := moved
    simp only [syntaxBits, termNext, raw, Option.any] at source
    rcases fields with _ | ⟨f, _ | ⟨ty, _ | ⟨label, _ | ⟨base, _ | ⟨extras, _ | ⟨a, rest⟩⟩⟩⟩⟩⟩ <;>
      simp [termParts] at source
    exact ⟨f, ty, label, base, extras, active, codeOfNode raw, target.symm⟩

private theorem markAccepted (k q cert r : Nat) (certOk : unpackNode cert = some (0,[k]))
    (held : mark k q r = true) :
    evaluate markChecks (tape q cert r) = 1 := by
  obtain ⟨head, base, rfl, rfl⟩ := markData k q r held
  rw [codeOfNode certOk]
  have hq : run (header 4 2) (packNode 4 [head,base]) = 1 := headerPacked 4 [head,base]
  have hr : run (header 5 5) (packNode 5 [head,(declaration head).1,k,base,0]) = 1 :=
    headerPacked 5 [head,(declaration head).1,k,base,0]
  simp only [markChecks, bothOne, markSource, numberedTarget, sameSlotOne, markBase, markLabel,
    markExtras, equalOne, frameSlot, atSlot, tape0, tape1, tape2, fieldPacked, hq, hr]
  exact ⟨True.intro, True.intro, rfl, rfl, rfl, rfl⟩

private theorem lowerAccepted (q cert r : Nat) (held : lower q r = true) :
    evaluate lowerChecks (tape q cert r) = 1 := by
  obtain ⟨head, ty, label, base, extras, active, rfl, rfl⟩ := lowerData q r held
  have hq : run (header 5 5) (packNode 5 [head,ty,label,base,extras]) = 1 :=
    headerPacked 5 [head,ty,label,base,extras]
  have hr : run (header 5 5) (packNode 5 [head,ty,label.pred,base,extras]) = 1 :=
    headerPacked 5 [head,ty,label.pred,base,extras]
  simp only [lowerChecks, bothOne, numberedSource, numberedTarget, sameSlotOne, lessOne,
    frameSlot, atSlot, tape0, tape2, fieldPacked, hq, hr]
  refine ⟨True.intro, True.intro, rfl, rfl, rfl, rfl, ?_⟩
  change label.pred < label
  cases label with
  | zero => exact (active rfl).elim
  | succ n => exact Nat.lt_succ_self n

private theorem addCheck (p g : Program 3) (v : List.Vector Nat 3) (b : Bool)
    (old : evaluate p v = b.toNat) (ok : b = true → evaluate g v = 1) :
    evaluate (conjunction p g) v = b.toNat := by
  rw [conjunctionEvaluation, old]
  cases b with
  | false => rfl
  | true => simp [ok rfl]

theorem exact_LabelFrontLeafFit : LabelFrontLeafFit := by
  intro entries heads leaves fit tag q cert r fs decoded
  have previous := fit tag q cert r fs decoded
  by_cases markTag : tag = 0
  · subst tag
    rw [labelFrontLeaf, if_pos rfl]
    apply addCheck _ _ _ _ previous
    intro accepted
    rcases fs with _ | ⟨label, _ | ⟨extra, rest⟩⟩
    · cases accepted
    · exact markAccepted label q cert r decoded accepted
    · cases accepted
  · by_cases lowerTag : tag = 1
    · subst tag
      rw [labelFrontLeaf, if_neg markTag, if_pos rfl]
      apply addCheck _ _ _ _ previous
      intro accepted
      cases fs with
      | nil => exact lowerAccepted q cert r accepted
      | cons _ _ => cases accepted
    · simpa only [labelFrontLeaf, if_neg markTag, if_neg lowerTag] using previous

#print axioms exact_LabelFrontLeafFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkNumericProofV1
