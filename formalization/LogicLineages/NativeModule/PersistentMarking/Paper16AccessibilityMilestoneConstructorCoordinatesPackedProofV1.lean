module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

/-! Evaluation at the literal arithmetic node codecs and no surrogate headers. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open NumberedWindowAtomicPositiveTargets (packedAddress)
open NumberedWindowAtomicRawStepFieldProof (nodePacked)
open NumberedWindowFieldAlgorithm (pack packNode unpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext rawLeast)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (field cursor run nodeGood)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue nodeArity)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (baseSlots extraSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1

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
  | succ i ih => rw [cursor,applyValue,ih,tailPacked,dropTail]

theorem fieldPacked (tag : Nat) (xs : List Nat) (i : Nat) :
    run (field i) (packNode tag xs) = (xs.drop i).headD 0 := by
  rw [field,applyValue,cursorPacked,headPacked]

private theorem headerPacked (tag : Nat) (xs : List Nat) : run (header tag xs.length) (packNode tag xs) = 1 :=
  (nodeArity (literal 1 tag) xs.length (packNode tag xs) tag
    (literalEvaluation 1 tag (packNode tag xs ::ᵥ nil))).2 ⟨xs,nodePacked tag xs,rfl⟩

private theorem headerReject (i j arity : Nat) (xs : List Nat) (different : i ≠ j) :
    run (header i arity) (packNode j xs) = 0 := by
  have no : run (header i arity) (packNode j xs) ≠ 1 := by
    intro yes
    obtain ⟨fs,seen,_⟩ := (nodeArity (literal 1 i) arity (packNode j xs) i
      (literalEvaluation 1 i (packNode j xs ::ᵥ nil))).mp yes
    rw [nodePacked] at seen
    exact different (congrArg Prod.fst (Option.some.inj seen)).symm
  have bits : run (header i arity) (packNode j xs) = 0 ∨
      run (header i arity) (packNode j xs) = 1 := by
    unfold run header nodeGood
    rw [conjunctionEvaluation]
    split <;> simp
  exact bits.resolve_right no

private theorem branchRun (p q r : Program 1) (x : Nat) :
    run (branch p q r) x = if run p x = 0 then run q x else run r x :=
  evalBranch p q r (x ::ᵥ nil)

theorem exact_PackedOrdinaryCoordinates : PackedOrdinaryCoordinates := by
  intro c t f bs
  let raw := packNode 4 [f,bs]
  let x := packedAddress c t raw
  have context : run rawContext x = c := fieldPacked 3 [c,t,raw] 0
  have rawRead : run rawLeast x = raw := fieldPacked 3 [c,t,raw] 2
  have head : run headCode x = f := by
    rw [headCode,applyValue,rawRead,fieldPacked]
    rfl
  have ord : run ordinaryHeader x = 1 := by
    rw [ordinaryHeader,applyValue,rawRead]
    exact headerPacked 4 [f,bs]
  have num : run numberedHeader x = 0 := by
    rw [numberedHeader,applyValue,rawRead]
    exact headerReject 5 4 5 [f,bs] (by decide)
  refine ⟨context,head,ord,num,?_,?_⟩
  · rw [baseSlots,branchRun,num,if_pos rfl,applyValue,rawRead,fieldPacked]
    rfl
  · rw [extraSlots,branchRun,num,if_pos rfl] <;> rfl

theorem exact_PackedNumberedCoordinates : PackedNumberedCoordinates := by
  intro c t f k bs es
  let raw := packNode 5 [f,t,k,bs,es]
  let x := packedAddress c t raw
  have context : run rawContext x = c := fieldPacked 3 [c,t,raw] 0
  have rawRead : run rawLeast x = raw := fieldPacked 3 [c,t,raw] 2
  have head : run headCode x = f := by
    rw [headCode,applyValue,rawRead,fieldPacked]
    rfl
  have ord : run ordinaryHeader x = 0 := by
    rw [ordinaryHeader,applyValue,rawRead]
    exact headerReject 4 5 2 [f,t,k,bs,es] (by decide)
  have num : run numberedHeader x = 1 := by
    rw [numberedHeader,applyValue,rawRead]
    exact headerPacked 5 [f,t,k,bs,es]
  have label : run finiteLabelValue x = k := by
    rw [finiteLabelValue,applyValue,rawRead,fieldPacked]
    rfl
  refine ⟨context,head,ord,num,label,?_,?_⟩
  · rw [baseSlots,branchRun,num,if_neg Nat.one_ne_zero,applyValue,rawRead,fieldPacked]
    rfl
  · rw [extraSlots,branchRun,num,if_neg Nat.one_ne_zero,applyValue,rawRead,fieldPacked]
    rfl

#print axioms exact_PackedOrdinaryCoordinates
#print axioms exact_PackedNumberedCoordinates

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
