module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericProofV2
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalArithmeticProgramsEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundRowsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserRawPairProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOrderedMinimumNumericStepProof

/-! Exact callback from the original cursor and calibrated shift.
Frozen target SHA-256 `80b71e21c6bbe7dde7dfcab695f6a26ff7f5f68ba27b562254afde1d5da395d7`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalArithmeticProgramsEvaluationProof (exactAdditionEvaluation)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne exactSubtractionEvaluation)
open ID1Completion.InternalLessThanEvaluationProof (exactLessThanEvaluation)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (pack packNode)
open NumberedWindowAtomicRawStepFieldProof (unpackPacked nodePacked)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (compositeTwo literalEvaluation)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalConsOf evalBinaryComposition)
open NumberedWindowInternalLiteralSingletonBoundMachineProof (shiftHitValue)
open NumberedWindowInternalLiteralSingletonBoundRowsNumericProof (exact_LiteralBoundFields)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParserRawPairProof (encodedPair)
open NumberedWindowInternalSparsePathEnvelope (run applyUnary field cursor)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalSparseOrderedMinimumNumericStepProof (unaryValue)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (boundArgumentAddress)
open Paper16AccessibilityMilestoneStructuralStackRawTargetsV1 (boundRaw rawValues entryAddress addressRaw)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2
open Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericTargetsV2 (cursorCode)
open Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericProofV2 (exact_StackMatrixCursorIteration)
open Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitTargetsV1

private abbrev tape (e depth ty idx : Nat) : List.Vector Nat 3 :=
  e ::ᵥ depth ::ᵥ packNode 1 [ty,idx] ::ᵥ nil

private theorem fields (e depth ty idx : Nat) :
    evaluate (stackField 0) (tape e depth ty idx) = ty ∧
      evaluate (stackField 1) (tape e depth ty idx) = idx := by
  have reads := exact_LiteralBoundFields _ ty idx (nodePacked 1 [ty,idx])
  constructor
  · unfold stackField
    rw [evaluate,vectorOne]
    exact reads.1
  · unfold stackField
    rw [evaluate,vectorOne]
    exact reads.2

private theorem call (p : Program 1) (q : Program n) (xs : List.Vector Nat n) :
    evaluate (callOne p q) xs = run p (evaluate q xs) := by
  unfold callOne
  exact unaryValue p q xs

private theorem state (es : List Nat) (depth ty idx : Nat) :
    evaluate stackAfterLocal (tape (pack es) depth ty idx) =
      cursorCode (pack (es.drop (idx-depth))) (idx-depth-es.length) := by
  let xs := tape (pack es) depth ty idx
  have initial : evaluate matrixStackInitial xs = cursorCode (pack es) 0 := by
    rw [matrixStackInitial,evalConsOf]
    rfl
  have count :
      evaluate (binary ID1Completion.InternalEqualityTest.subtract (.projection 1) (stackField 1)) xs =
        idx-depth := by
    rw [binary,compositeTwo,(fields (pack es) depth ty idx).2]
    exact exactSubtractionEvaluation depth idx
  change evaluate stackAfterLocal xs = _
  rw [stackAfterLocal,evalBinaryComposition,count,initial]
  simpa only [Nat.zero_add] using exact_StackMatrixCursorIteration es 0 (idx-depth)

private theorem stateFields (es : List Nat) (depth ty idx : Nat) :
    evaluate matrixStackRemaining (tape (pack es) depth ty idx) = pack (es.drop (idx-depth)) ∧
    evaluate matrixStackExcess (tape (pack es) depth ty idx) = idx-depth-es.length := by
  have halves := headTailOfCell (cellAt (pack (es.drop (idx-depth))) (idx-depth-es.length))
  constructor
  · rw [matrixStackRemaining,call,state]
    exact halves.1
  · rw [matrixStackExcess,call,state]
    exact halves.2

private theorem readAddress (ctx ty raw : Nat) : run rawLeast (packNode 3 [ctx,ty,raw]) = raw := by
  have outer := (headTailOfCell (cellAt 3 (pack [ctx,ty,raw]))).2
  have first : run cellTail (pack [ctx,ty,raw]) = pack [ty,raw] :=
    (headTailOfCell (cellAt ctx (pack [ty,raw]))).2
  have second : run cellTail (pack [ty,raw]) = pack [raw] :=
    (headTailOfCell (cellAt ty (pack [raw]))).2
  have last : run cellHead (pack [raw]) = raw := (headTailOfCell (cellAt raw 0)).1
  simp only [rawLeast,field,cursor,applyValue,packNode,outer,first,second,last]

private theorem firstRaw (ctx ty raw : Nat) (es : List Nat) :
    run (applyUnary rawLeast boundArgumentAddress) (pack (matrixEntryCode (ctx,ty,raw)::es)) =
      raw := by
  have first := (headTailOfCell (cellAt (matrixEntryCode (ctx,ty,raw)) (pack es))).1
  have entry := (headTailOfCell (cellAt ty (packNode 3 [ctx,ty,raw]))).2
  change run (applyUnary rawLeast boundArgumentAddress)
    (pair (matrixEntryCode (ctx,ty,raw)) (pack es) + 1) = _
  rw [applyValue,boundArgumentAddress,applyValue,first]
  change run rawLeast (run cellTail (pair ty (packNode 3 [ctx,ty,raw]) + 1)) = _
  rw [entry,readAddress]

private theorem rawRead (entry : Nat × Nat × Nat) :
    addressRaw (entryAddress (matrixEntryCode entry)) = entry.2.2 := by
  obtain ⟨ctx,ty,raw⟩ := entry
  have h : entryAddress (matrixEntryCode (ctx,ty,raw)) = packNode 3 [ctx,ty,raw] := by
    simp only [entryAddress,matrixEntryCode,Nat.pred_succ,encodedPair,Option.map_some,Option.getD_some]
  rw [h]
  simp only [addressRaw,nodePacked,Option.map_some,Option.getD_some]
  rfl

private theorem values (es : List (Nat × Nat × Nat)) :
    rawValues (pack (es.map matrixEntryCode)) = es.map (fun entry => entry.2.2) := by
  rw [rawValues,unpackPacked,Option.getD_some]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,rawRead,ih]

private theorem suffixMap {α β : Type} (f : α → β) (es : List α) (n : Nat) :
    (es.map f).drop n = (es.drop n).map f := by
  induction n generalizing es with
  | zero => rfl
  | succ n ih =>
    cases es with
    | nil => simp
    | cons a es => exact ih es

private theorem suffixRead (es : List Nat) (n raw : Nat) (tail : List Nat)
    (h : es.drop n = raw::tail) : n < es.length ∧ es.getD n 0 = raw := by
  induction n generalizing es with
  | zero =>
    change es = raw::tail at h
    subst es
    exact ⟨by simp,rfl⟩
  | succ n ih =>
    cases es with
    | nil => simp at h
    | cons a es =>
      change es.drop n = _ at h
      obtain ⟨lt,rd⟩ := ih es h
      exact ⟨by simpa using Nat.succ_lt_succ lt,rd⟩

private theorem unboundValue (e depth ty idx excess : Nat)
    (h : evaluate matrixStackExcess (tape e depth ty idx) = excess) :
    evaluate matrixUnboundSeed (tape e depth ty idx) = packNode 1 [ty,depth+excess] + 1 := by
  let xs := tape e depth ty idx
  have indexValue : evaluate matrixRetainedIndex xs = depth+excess := by
    rw [matrixRetainedIndex,binary,compositeTwo,h]
    exact exactAdditionEvaluation depth excess
  change evaluate matrixUnboundSeed xs = _
  rw [matrixUnboundSeed,call]
  change evaluate _ xs + 1 = _
  rw [evalConsOf,evalConsOf,evalConsOf,literalEvaluation,(fields e depth ty idx).1,indexValue]
  rfl

theorem exact_StackMatrixBoundFitAtPositiveDepth : StackMatrixBoundFitAtPositiveDepth := by
  intro H shift es depth ty idx positive
  let entries := es.map matrixEntryCode
  let e := pack entries
  let xs := tape e depth ty idx
  have depthRead : evaluate (.projection 1 : Program 3) xs = depth := rfl
  have branchValue :
      evaluate (binary ID1Completion.InternalLessThan.ltTest (stackField 1) (.projection 1)) xs =
        if idx < depth then 1 else 0 := by
    rw [binary,compositeTwo,(fields e depth ty idx).2,depthRead]
    exact exactLessThanEvaluation idx depth
  have cursorValues := stateFields entries depth ty idx
  change evaluate (stackMatrixBound H) xs = boundRaw (rawValues e) depth ty idx + 1
  rw [stackMatrixBound,evalBranch,depthRead,if_neg (Nat.ne_of_gt positive),matrixBoundAtDepth,
    evalBranch,branchValue,boundRaw]
  by_cases localIndex : idx < depth
  · simp only [if_pos localIndex,if_neg (by decide : (1 : Nat) ≠ 0)] <;> rfl
  · simp only [if_neg localIndex,if_pos rfl]
    rw [evalBranch,cursorValues.1]
    rw [show e = pack (es.map matrixEntryCode) from rfl,values]
    cases dropped : es.drop (idx-depth) with
    | nil =>
      have size : es.length ≤ idx-depth := by
        have zeroLength := congrArg List.length dropped
        simp only [List.length_drop,List.length_nil] at zeroLength
        omega
      have noEntry : ¬ idx-depth < (es.map (fun entry => entry.2.2)).length := by
        simpa only [List.length_map] using Nat.not_lt.mpr size
      have et : entries.drop (idx-depth) = [] := by
        rw [show entries = es.map matrixEntryCode from rfl,suffixMap,dropped]
        rfl
      have indexEq : depth+(idx-depth-entries.length) = idx-(es.map (fun e => e.2.2)).length := by
        change depth+(idx-depth-(es.map matrixEntryCode).length) = _
        simp only [List.length_map]
        omega
      rw [et]
      change (if (0 : Nat) = 0 then evaluate matrixUnboundSeed xs
        else evaluate (.composition H ![matrixStackArg,.projection 1]) xs) = _
      simp only [if_pos rfl,if_neg noEntry]
      rw [unboundValue e depth ty idx _ cursorValues.2,indexEq] <;> simp only [if_true]
    | cons x tail =>
      obtain ⟨ctx,argTy,raw⟩ := x
      have selected : (es.map (fun entry => entry.2.2)).drop (idx-depth) =
          raw :: tail.map (fun entry => entry.2.2) := by
        rw [suffixMap,dropped]
        rfl
      have ⟨existsEntry,getEntry⟩ := suffixRead _ _ _ _ selected
      have et : entries.drop (idx-depth) = matrixEntryCode (ctx,argTy,raw) :: tail.map matrixEntryCode := by
        rw [show entries = es.map matrixEntryCode from rfl,suffixMap,dropped]
        rfl
      have packedNonzero :
          pack (matrixEntryCode (ctx,argTy,raw) :: tail.map matrixEntryCode) ≠ 0 := by
        change pair _ _ + 1 ≠ 0
        omega
      have argRead : evaluate matrixStackArg xs = raw := by
        rw [matrixStackArg,call,cursorValues.1,et]
        exact firstRaw ctx argTy raw (tail.map matrixEntryCode)
      rw [et,if_neg packedNonzero,if_pos existsEntry,evalBinaryComposition,argRead,depthRead,getEntry]
      exact shift raw depth

#print axioms exact_StackMatrixBoundFitAtPositiveDepth

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitProofV1

