module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

/-! The original lexical numeric fold has no requirements at literal nil lists.
Frozen target SHA-256 `20167dae29c9a2712d393a47002273e6e3c19b8f50fd1bc51d8da9e1a4097b19`. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNullaryFrontNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowPRInternalControl List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalAcceptanceCalibrationProof (evalBranch evalZeroTest actualConjunctionEvaluation)
open NumberedWindowScalarAlgorithm (Settings admitted)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowLexicalAlgorithm (requirements holds)
open NumberedWindowFieldAlgorithm (unpackNode unpack pack)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowInternalSparseTypedRawTargets (packedWindow)
open NumberedWindowInternalAuxWindowMemoTargets (intrinsicWindow intrinsicType)
open NumberedWindowInternalCoverHeaderFieldsNumericProof (exact_CoverHeaderUnpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_ActualEncodedOutput)
open NumberedWindowInternalSparsePathEnvelope (run field cursor nodeGood)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorTwo)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedMultisetNumeric (numbersNumber)
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (contextParsed)
open Paper16AccessibilityMilestoneStructuralStackNullaryFrontTargetsV1

private theorem ordinaryField {raw head arg : Nat} (read : unpackNode raw = some (4,[head,arg])) :
    run (field 1) raw = arg := by
  rw [codeOfNode read]
  have root := (headTailOfCell (cellAt 4 (pack [head,arg]))).2
  have next : run cellTail (pack [head,arg]) = pack [arg] := (headTailOfCell (cellAt head (pack [arg]))).2
  have last : run cellHead (pack [arg]) = arg := (headTailOfCell (cellAt arg (pack []))).1
  change run (field 1) (pair 4 (pack [head,arg])+1) = arg
  simp only [field,cursor,applyValue,root,next,last]

private theorem numberedFields {raw head ty id ls rs : Nat} (read : unpackNode raw = some (5,[head,ty,id,ls,rs])) :
    run (field 3) raw = ls ∧ run (field 4) raw = rs := by
  rw [codeOfNode read]
  have root := (headTailOfCell (cellAt 5 (pack [head,ty,id,ls,rs]))).2
  have first : run cellTail (pack [head,ty,id,ls,rs]) = pack [ty,id,ls,rs] :=
    (headTailOfCell (cellAt head (pack [ty,id,ls,rs]))).2
  have second : run cellTail (pack [ty,id,ls,rs]) = pack [id,ls,rs] :=
    (headTailOfCell (cellAt ty (pack [id,ls,rs]))).2
  have third : run cellTail (pack [id,ls,rs]) = pack [ls,rs] :=
    (headTailOfCell (cellAt id (pack [ls,rs]))).2
  have left : run cellHead (pack [ls,rs]) = ls := (headTailOfCell (cellAt ls (pack [rs]))).1
  have fourth : run cellTail (pack [ls,rs]) = pack [rs] := (headTailOfCell (cellAt ls (pack [rs]))).2
  have right : run cellHead (pack [rs]) = rs := (headTailOfCell (cellAt rs (pack []))).1
  change run (field 3) (pair 5 (pack [head,ty,id,ls,rs])+1) = ls ∧
    run (field 4) (pair 5 (pack [head,ty,id,ls,rs])+1) = rs
  simp only [field,cursor,applyValue,root,first,second,third,left,fourth,right] <;> simp

private theorem headerBits (tag arity raw : Nat) :
    run (header tag arity) raw = 0 ∨ run (header tag arity) raw = 1 := by
  unfold run header nodeGood
  rw [actualConjunctionEvaluation]
  split <;> simp

private theorem isEmpty (i raw : Nat) :
    run (emptyField i) raw = if run (field i) raw = 0 then 1 else 0 := by
  rw [emptyField,applyValue]
  exact evalZeroTest _

private theorem nullaryShape (raw : Nat) (actual : run nullaryHead raw ≠ 0) :
    (∃ head, unpackNode raw = some (4,[head,0])) ∨
      (∃ head ty id, unpackNode raw = some (5,[head,ty,id,0,0])) := by
  change evaluate (branch (header 4 2) (InternalAcceptance.conjunction (header 5 5)
    (InternalAcceptance.conjunction (emptyField 3) (emptyField 4))) (emptyField 1)) (raw ::ᵥ nil) ≠ 0 at actual
  rw [evalBranch] at actual
  rcases headerBits 4 2 raw with zero | one
  · have hz : evaluate (header 4 2) (raw ::ᵥ nil) = 0 := zero
    rw [if_pos hz,actualConjunctionEvaluation,actualConjunctionEvaluation] at actual
    by_cases hdr : evaluate (header 5 5) (raw ::ᵥ nil) = 1
    · obtain ⟨fs,parsed,len⟩ := (exact_CoverHeaderUnpackNode 5 5 raw).mp hdr
      rcases fs with _ | ⟨head,_ | ⟨ty,_ | ⟨id,_ | ⟨ls,_ | ⟨rs,_ | ⟨extra,tail⟩⟩⟩⟩⟩⟩ <;> simp at len
      obtain ⟨fl,fr⟩ := numberedFields parsed
      have el : evaluate (emptyField 3) (raw ::ᵥ nil) = if ls = 0 then 1 else 0 := by
        change run (emptyField 3) raw = _
        rw [isEmpty,fl]
      have er : evaluate (emptyField 4) (raw ::ᵥ nil) = if rs = 0 then 1 else 0 := by
        change run (emptyField 4) raw = _
        rw [isEmpty,fr]
      rw [el,er] at actual
      by_cases nilLeft : ls = 0 <;> by_cases nilRight : rs = 0 <;> simp_all
    · simp [hdr] at actual
  · have on : evaluate (header 4 2) (raw ::ᵥ nil) = 1 := one
    rw [on,if_neg Nat.one_ne_zero] at actual
    obtain ⟨fs,parsed,len⟩ := (exact_CoverHeaderUnpackNode 4 2 raw).mp one
    rcases fs with _ | ⟨head,_ | ⟨arg,_ | ⟨extra,tail⟩⟩⟩ <;> simp at len
    change run (emptyField 1) raw ≠ 0 at actual
    rw [isEmpty,ordinaryField parsed] at actual
    by_cases empty : arg = 0 <;> simp_all

private theorem tableLength (n : Nat) : (NumberedWindowLexicalAlgorithm.table n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [NumberedWindowLexicalAlgorithm.table,ih]

private theorem tableFirst (n : Nat) :
    ((NumberedWindowLexicalAlgorithm.table (n+1)).getD 0 default).2 =
      NumberedWindowLexicalAlgorithm.empty := by
  have read (m : Nat) : (NumberedWindowLexicalAlgorithm.table (m+1))[0]? = some (requirements 0) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change ((NumberedWindowLexicalAlgorithm.table (m+1)) ++ [requirements (m+1)])[0]? =
        some (requirements 0)
      rw [List.getElem?_append_left (by rw [tableLength]; omega)]
      exact ih
  rw [List.getD_eq_getElem?_getD,read]
  rfl

private theorem noSlots (raw : Nat)
    (shape : (∃ head, unpackNode raw = some (4,[head,0])) ∨
      (∃ head ty id, unpackNode raw = some (5,[head,ty,id,0,0]))) :
    (requirements raw).1.2 = [] := by
  rcases shape with ⟨head,read⟩ | ⟨head,ty,id,read⟩
  · have listZero : ((NumberedWindowLexicalAlgorithm.table raw).getD 0 default).2 =
        NumberedWindowLexicalAlgorithm.empty := by
      rw [codeOfNode read]
      exact tableFirst _
    simp only [List.getD_eq_getElem?_getD] at listZero
    simp [requirements,NumberedWindowLexicalAlgorithm.termNext,read,
      NumberedWindowLexicalAlgorithm.termParts,NumberedWindowLexicalAlgorithm.restrict,listZero,
      NumberedWindowLexicalAlgorithm.empty]
  · have listZero : ((NumberedWindowLexicalAlgorithm.table raw).getD 0 default).2 =
        NumberedWindowLexicalAlgorithm.empty := by
      rw [codeOfNode read]
      exact tableFirst _
    simp only [List.getD_eq_getElem?_getD] at listZero
    simp [requirements,NumberedWindowLexicalAlgorithm.termNext,read,
      NumberedWindowLexicalAlgorithm.termParts,NumberedWindowLexicalAlgorithm.restrict,
      NumberedWindowLexicalAlgorithm.join,listZero,NumberedWindowLexicalAlgorithm.empty]

private theorem intrinsicIndependent (s : Settings) (ctx raw : Nat)
    (closed : (requirements raw).1.2 = []) :
    intrinsicWindow s ctx raw = if (unpack ctx).isSome then intrinsicWindow s 0 raw else 0 := by
  have same (g : List Nat) : admitted s g (intrinsicType raw) raw =
      admitted s [] (intrinsicType raw) raw := by
    simp [admitted,NumberedWindowLexicalAlgorithm.typed,holds,closed]
  unfold intrinsicWindow packedWindow
  cases report : unpack ctx with
  | none => simp [report]
  | some g =>
    change (if admitted s g (intrinsicType raw) raw = true then intrinsicType raw + 1 else 0) =
      if admitted s [] (intrinsicType raw) raw = true then intrinsicType raw + 1 else 0
    rw [same g]

private theorem closedValue (base : Program 2) (ctx raw : Nat) :
    evaluate (closedContextCall base) (ctx ::ᵥ raw ::ᵥ nil) = evaluate base (0 ::ᵥ raw ::ᵥ nil) := by
  change evaluate base (List.Vector.ofFn fun i : Fin 2 =>
    evaluate ((![constantZero 2,.projection 1] : Fin 2 → Program 2) i) (ctx ::ᵥ raw ::ᵥ nil)) = _
  rw [vectorTwo]
  rfl

theorem exact_NullaryHeadBaseCalibrated : NullaryHeadBaseCalibrated := by
  intro s base fit ctx raw
  let xs := ctx ::ᵥ raw ::ᵥ nil
  have selected : evaluate (onRaw nullaryHead) xs = run nullaryHead raw := rfl
  change evaluate (nullaryHeadBase base) xs = intrinsicWindow s ctx raw
  rw [nullaryHeadBase,evalBranch,selected]
  by_cases off : run nullaryHead raw = 0
  · rw [if_pos off]
    exact fit ctx raw
  · rw [if_neg off,evalBranch,closedValue,fit]
    have parsed : evaluate contextParsed xs = evaluate parser (ctx ::ᵥ nil) := rfl
    have zero : evaluate (constantZero 2) xs = 0 := rfl
    rw [parsed,zero,exact_ActualEncodedOutput, intrinsicIndependent s ctx raw (noSlots raw (nullaryShape raw off))]
    cases report : unpack ctx with
    | none => rfl
    | some g =>
      change (if numbersNumber g + 1 = 0 then 0 else intrinsicWindow s 0 raw) = intrinsicWindow s 0 raw
      rw [if_neg (Nat.succ_ne_zero _)]

#print axioms exact_NullaryHeadBaseCalibrated

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackNullaryFrontNumericProofV1
