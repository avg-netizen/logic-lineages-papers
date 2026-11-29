module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericProofV2
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowShiftChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowBindingBaseProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementNumericFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralSingletonBoundRowsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserRawPairProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseOrderedMinimumNumericStepProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! The bound callback with a decoded original addressed stack.
Frozen target SHA-256 `a79d5a6dc70738fb8aebca8721ed6b0da58325b3493f4bb022d7c70bd2070848`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameProofV2

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne)
open NumberedWindowSyntax (NTerm NArgs substitute shift)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowBindingBaseProof (getNoneLength shiftZero)
open NumberedWindowShiftChecks (exact_ShiftOutput)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowFieldAlgorithm (pack packNode)
open NumberedWindowAtomicRawStepFieldProof (unpackPacked nodePacked)
open NumberedWindowInternalAtomicRefinementNumericFieldsProof (literalFields)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalFreshProbeParsedEmitter (rawLeast)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalConsOf evalBinaryComposition)
open NumberedWindowInternalLiteralSingletonBoundRowsNumericProof (exact_LiteralBoundFields)
open NumberedWindowInternalSparseFieldParserRawPairProof (encodedPair)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparsePathEnvelope (run applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalSparseOrderedMinimumNumericStepProof (unaryValue)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (seedInput boundArgumentAddress)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1
open Paper16AccessibilityMilestoneStructuralStackRawTargetsV1 (entryAddress addressRaw rawValues boundRaw)
open Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericTargetsV2 (cursorCode)
open Paper16AccessibilityMilestoneStructuralStackMatrixCursorNumericProofV2 (exact_StackMatrixCursorIteration)
open Paper16AccessibilityMilestoneStructuralStackMatrixBoundTargetsV2 (stackMatrixBound stackBoundZero)
open Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitTargetsV1 (matrixEntryCode)
open Paper16AccessibilityMilestoneStructuralStackMatrixSlotFitProofV1 (exact_StackMatrixBoundFitAtPositiveDepth)
open Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameTargetsV2

private theorem boundCode (ty : Ty) (i : Nat) :
    encodeTerm (.bound ty i) = packNode 1 [encodeTy ty,i] := by
  simp only [encodeTerm,exact_ExactTaggedNodeCodec.1]

private theorem listLength (values : NArgs) : values.toList.length = values.length := by
  cases values with
  | nil => rfl
  | cons a rem =>
    simp only [NArgs.toList,NArgs.length,List.length_cons,listLength rem,Nat.add_comm]
termination_by sizeOf values

private theorem lookupValue (map : NTerm → Nat) (values : NArgs) (idx : Nat) (a : NTerm)
    (found : values.get idx = some a) :
    idx < values.length ∧ (values.toList.map map).getD idx 0 = map a := by
  cases values with
  | nil =>
    simp [NArgs.get] at found
  | cons h tail =>
    cases idx with
    | zero =>
      change some h = some a at found
      cases found
      exact ⟨by simp [NArgs.length],rfl⟩
    | succ i =>
      change tail.get i = some a at found
      obtain ⟨lt,rd⟩ := lookupValue map tail i a found
      exact ⟨by rw [NArgs.length,Nat.add_comm 1]; exact Nat.succ_lt_succ lt,rd⟩
termination_by sizeOf values

private theorem droppedHead (map : NTerm → Nat) (values : NArgs) (i : Nat) :
    ((values.toList.map map).drop i).head? = (values.get i).map map := by
  cases values with
  | nil => cases i <;> rfl
  | cons a tail =>
    cases i with
    | zero => rfl
    | succ i => exact droppedHead map tail i
termination_by sizeOf values

private theorem rawList (dst : Nat) (values : NArgs) :
    rawValues (encodedFrameEntries dst values) = values.toList.map encodeTerm := by
  have raw (q : NTerm) : addressRaw (entryAddress (matrixEntryCode (encodedEntry dst q))) = encodeTerm q := by
    have entry : entryAddress (matrixEntryCode (encodedEntry dst q)) =
        packNode 3 [dst,encodeTy q.type,encodeTerm q] := by
      simp only [entryAddress,matrixEntryCode,encodedEntry,Nat.pred_succ,encodedPair,Option.map_some,Option.getD_some]
    rw [entry]
    simp only [addressRaw,nodePacked,Option.map_some,Option.getD_some]
    rfl
  have mapped (qs : List NTerm) :
      (qs.map (fun q => matrixEntryCode (encodedEntry dst q))).map
        (fun x => addressRaw (entryAddress x)) = qs.map encodeTerm := by
    induction qs with
    | nil => rfl
    | cons a tail ih => simp only [List.map_cons,raw,ih]
  rw [encodedFrameEntries,rawValues,unpackPacked,Option.getD_some]
  exact mapped values.toList

private theorem rawBound (dst : Nat) (values : NArgs) (depth : Nat) (ty : Ty) (i : Nat) :
    boundRaw (rawValues (encodedFrameEntries dst values)) depth (encodeTy ty) i =
      encodeTerm (substitute values depth (.bound ty i)) := by
  rw [rawList,boundRaw,substitute]
  by_cases inside : i < depth
  · simp only [if_pos inside,boundCode]
  · simp only [if_neg inside,List.length_map,listLength]
    cases found : values.get (i-depth) with
    | none => rw [if_neg (Nat.not_lt.mpr (getNoneLength values _ found)),boundCode]
    | some a =>
      obtain ⟨lt,rd⟩ := lookupValue encodeTerm values (i-depth) a found
      rw [if_pos lt,rd,exact_ShiftOutput,exact_TermCodec.2.1]
      rfl

private theorem atSeed (p : Program 1) (i : Fin 2) (x y : Nat) :
    evaluate (seedInput p i) (x ::ᵥ y ::ᵥ nil) =
      run p ((x ::ᵥ y ::ᵥ nil).get i) := by
  unfold seedInput run
  rw [evaluate,vectorOne]
  rfl

private theorem bareCursor (codes : List Nat) (ty i : Nat) :
    evaluate stackCursor (pack codes ::ᵥ packNode 1 [ty,i] ::ᵥ nil) =
      cursorCode (pack (codes.drop i)) (i-codes.length) := by
  let xs := pack codes ::ᵥ packNode 1 [ty,i] ::ᵥ nil
  have start : evaluate cursorInitial xs = cursorCode (pack codes) 0 := by
    rw [cursorInitial,evalConsOf]
    rfl
  have idx : evaluate (seedInput (field 1) 1) xs = i := by
    rw [atSeed]
    exact (exact_LiteralBoundFields _ ty i (nodePacked 1 [ty,i])).2
  rw [stackCursor,evalBinaryComposition,idx,start]
  simpa only [Nat.zero_add] using exact_StackMatrixCursorIteration codes 0 i

private theorem cursorEmpty (ty excess : Nat) :
    evaluate emitBoundCursor (cursorCode 0 excess ::ᵥ ty ::ᵥ nil) =
      packNode 1 [ty,excess] := by
  have head : run cellHead (cursorCode 0 excess) = 0 := (headTailOfCell (cellAt 0 excess)).1
  have tail : run cellTail (cursorCode 0 excess) = excess := (headTailOfCell (cellAt 0 excess)).2
  rw [emitBoundCursor,evalBranch,atSeed]
  change (if run cellHead (cursorCode 0 excess) = 0 then
    evaluate cursorBoundTerm (cursorCode 0 excess ::ᵥ ty ::ᵥ nil) else _) = _
  rw [head]
  simp only [if_true,cursorBoundTerm,evalConsOf,literalEvaluation,atSeed]
  change pair 1 (pair ty (pair (run cellTail (cursorCode 0 excess)) 0 + 1) + 1) + 1 = _
  rw [tail] <;> rfl

private theorem cursorHit (dst ty excess : Nat) (arg : NTerm) (rest : List Nat) :
    let remaining := pack (matrixEntryCode (encodedEntry dst arg)::rest)
    evaluate emitBoundCursor (cursorCode remaining excess ::ᵥ ty ::ᵥ nil) = encodeTerm arg := by
  intro remaining
  let key := matrixEntryCode (encodedEntry dst arg)
  let node := packNode 3 [dst,encodeTy arg.type,encodeTerm arg]
  have positive : remaining ≠ 0 := by
    change pair key (pack rest)+1 ≠ 0
    omega
  have got : run cellHead (cursorCode remaining excess) = remaining :=
    (headTailOfCell (cellAt remaining excess)).1
  have first : run cellHead remaining = key := (headTailOfCell (cellAt key (pack rest))).1
  have addr : run cellTail key = node := (headTailOfCell (cellAt (encodeTy arg.type) node)).2
  have least : run rawLeast node = encodeTerm arg := (literalFields dst (encodeTy arg.type) (encodeTerm arg)).2.2
  rw [emitBoundCursor,evalBranch,atSeed]
  change (if run cellHead (cursorCode remaining excess) = 0 then _ else
    evaluate cursorInsertedTerm (cursorCode remaining excess ::ᵥ ty ::ᵥ nil)) = _
  rw [got,if_neg positive,cursorInsertedTerm,atSeed]
  change run (applyUnary (applyUnary rawLeast boundArgumentAddress) cellHead) (cursorCode remaining excess) = _
  rw [applyValue,got,applyValue,boundArgumentAddress,applyValue,first,addr,least]

private theorem zeroFit (H : Program 2) (dst : Nat) (values : NArgs) (ty : Ty) (i : Nat) :
    evaluate (stackMatrixBound H) (encodedFrameEntries dst values ::ᵥ 0 ::ᵥ encodeTerm (.bound ty i) ::ᵥ nil) =
      encodeTerm (substitute values 0 (.bound ty i)) + 1 := by
  let f := fun q => matrixEntryCode (encodedEntry dst q)
  let codes := values.toList.map f
  let raw := packNode 1 [encodeTy ty,i]
  rw [boundCode,stackMatrixBound,evalBranch]
  change evaluate stackBoundZero (pack codes ::ᵥ 0 ::ᵥ raw ::ᵥ nil) = _
  rw [stackBoundZero,callOne,unaryValue]
  change evaluate (.composition cursorBoundSeed ![.projection 0,.projection 2])
    (pack codes ::ᵥ 0 ::ᵥ raw ::ᵥ nil) + 1 = _
  rw [evalBinaryComposition]
  change evaluate cursorBoundSeed (pack codes ::ᵥ raw ::ᵥ nil) + 1 = _
  rw [cursorBoundSeed,evalBinaryComposition,bareCursor,atSeed]
  have read : run (field 0) raw = encodeTy ty := (exact_LiteralBoundFields _ _ _ (nodePacked 1 _)).1
  change evaluate emitBoundCursor (cursorCode (pack (codes.drop i)) (i-codes.length) ::ᵥ
    run (field 0) raw ::ᵥ nil) + 1 = _
  rw [read,substitute,if_neg (Nat.not_lt_zero i),Nat.sub_zero]
  have hd := droppedHead f values i
  change (codes.drop i).head? = _ at hd
  cases found : values.get i with
  | none =>
    have no : codes.drop i = [] := by
      cases tail : codes.drop i with
      | nil => rfl
      | cons x xs => simp [tail,found] at hd
    have size : codes.length = values.length := by simp only [codes,List.length_map,listLength]
    rw [no,pack,cursorEmpty,size,boundCode]
  | some a =>
    have hit : ∃ tail, codes.drop i = f a :: tail := by
      cases tail : codes.drop i with
      | nil => simp [tail,found] at hd
      | cons x xs =>
        have eq : some x = some (f a) := by simpa [tail,found] using hd
        exact ⟨xs,by rw [Option.some.inj eq]⟩
    obtain ⟨tail,st⟩ := hit
    rw [st,cursorHit]
    change encodeTerm a + 1 = encodeTerm (shift 0 0 a) + 1
    rw [shiftZero]

theorem exact_ActualStackMatrixEncodedBoundFit : ActualStackMatrixEncodedBoundFit := by
  intro H fitting dst values depth ty i
  cases depth with
  | zero => exact zeroFit H dst values ty i
  | succ d =>
    let entries := values.toList.map (encodedEntry dst)
    have applied := exact_StackMatrixBoundFitAtPositiveDepth H fitting entries (d+1) (encodeTy ty) i (by omega)
    change evaluate (stackMatrixBound H) (encodedFrameEntries dst values ::ᵥ (d+1) ::ᵥ
      encodeTerm (.bound ty i) ::ᵥ nil) = _
    rw [boundCode,← rawBound]
    simpa only [entries,encodedFrameEntries,List.map_map,Function.comp_def] using applied

#print axioms exact_ActualStackMatrixEncodedBoundFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackMatrixEncodedFrameProofV2

