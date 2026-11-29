module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLexicalSlotNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! All-input calibration on literal target SHA-256
`6f6aeebd3ab47b7b1857af8863630e3b9625395cd91ac9b37cf90d6090c95699`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafNumericProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram GorbowVerifierNormalization List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (branch constantZero)
open InternalAcceptanceCalibrationProof (evalBranch evalNormalize actualConjunctionEvaluation)
open InternalEqualityTest (equalityTest)
open InternalEqualityTestEvaluationProof (exactEqualityEvaluation vectorThree)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowAddressAlgorithm (typeBit)
open NumberedWindowAnnotationAlgorithm (annotations)
open NumberedWindowAdmissionAlgorithm (rawBits)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowFieldAlgorithm (pack unpack unpackNode)
open NumberedWindowInternalAuxWindowMemoTargets (intrinsicWindow intrinsicType typeGuard)
open NumberedWindowInternalAuxWindowStepTargets (TypeGuardCalibrated)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalCoverHeaderFieldsNumericProof (exact_CoverHeaderUnpackNode)
open NumberedWindowInternalCoverLexicalBoundWindowTargets (lexicalGuard)
open NumberedWindowInternalCoverLexicalSlotTargets
open NumberedWindowInternalCoverLexicalSlotNumericProof (exact_CoverPhysicalContextDrop)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (compositeTwo)
open NumberedWindowInternalSparseFieldCell (cellGood cellHead cellTail)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (encodeResult)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_ActualEncodedOutput)
open NumberedWindowInternalSparsePathEnvelope (nodeGood run field cursor applyUnary)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt flagOfCell headTailOfCell packOfUnpack)
open NumberedWindowInternalSparseTypedRawTargets (packedWindow)
open NumberedWindowLexicalAlgorithm (requirements holds slot)
open NumberedWindowScalarAlgorithm (Settings admitted)
open NumberedWindowSyntaxAlgorithm (syntaxBits)
open Paper16AccessibilityMilestoneStructuralStackLexicalLeafTargetsV1
open Paper16AccessibilityMilestoneVariableFrontWindowTargetsV2 (contextParsed variableGuard variableResult)

private theorem droppedHead (i : Nat) (g : List Nat) : (g.drop i)[0]? = g[i]? := by
  induction i generalizing g with
  | zero => simp
  | succ i ih =>
    cases g with
    | nil => simp
    | cons h rest => exact ih rest

private theorem slotAtKey (i ctx ty key : Nat)
    (report : evaluate dropped (i ::ᵥ ctx ::ᵥ ty ::ᵥ nil) = key) :
    evaluate slotCheck (i ::ᵥ ctx ::ᵥ ty ::ᵥ nil) =
      if run cellGood key = 1 ∧ run cellHead key = ty then 1 else 0 := by
  let xs := i ::ᵥ ctx ::ᵥ ty ::ᵥ nil
  have comparison : evaluate (binary equalityTest atType (.projection 2)) xs =
      if run cellHead key = ty then 1 else 0 := by
    unfold binary
    rw [compositeTwo]
    change evaluate equalityTest (run cellHead (evaluate dropped xs) ::ᵥ ty ::ᵥ nil) = _
    rw [report,exactEqualityEvaluation]
  have existsCell : evaluate inhabited xs = run cellGood key := by
    change run cellGood (evaluate dropped xs) = _
    rw [report]
  change evaluate slotCheck xs = _
  rw [slotCheck,actualConjunctionEvaluation,comparison,existsCell]
  by_cases same : run cellHead key = ty <;> simp only [same,if_true,if_false,Nat.zero_ne_one,
    and_false,and_true]

private theorem slotValue (g : List Nat) (i ty : Nat) :
    evaluate slotCheck (i ::ᵥ pack g ::ᵥ ty ::ᵥ nil) = (g[i]? == some ty).toNat := by
  have key : evaluate dropped (i ::ᵥ pack g ::ᵥ ty ::ᵥ nil) = pack (g.drop i) :=
    exact_CoverPhysicalContextDrop i g
  rw [slotAtKey i (pack g) ty (pack (g.drop i)) key,← droppedHead i g]
  cases g.drop i with
  | nil =>
    have zero : run cellGood (pack []) = 0 := by
      change evaluate cellGood (0 ::ᵥ nil) = 0
      unfold cellGood
      rw [evalBranch]
      rfl
    simp only [zero,Nat.zero_ne_one,false_and,if_false] <;> rfl
  | cons a t =>
    have good : run cellGood (pack (a :: t)) = 1 := flagOfCell (cellAt a (pack t))
    have head : run cellHead (pack (a :: t)) = a := (headTailOfCell (cellAt a (pack t))).1
    rw [good,head]
    change (if 1 = 1 ∧ a = ty then 1 else 0) = (a == ty).toNat
    by_cases same : a = ty
    · subst a
      simp
    · have different : (a == ty) = false := beq_eq_false_iff_ne.mpr same
      simp only [same,different,and_false,if_false] <;> rfl

private theorem fields {raw ty idx : Nat} (read : unpackNode raw = some (1,[ty,idx])) :
    run (field 0) raw = ty ∧ run (field 1) raw = idx := by
  rw [codeOfNode read]
  have outer := (headTailOfCell (cellAt 1 (pack [ty,idx]))).2
  have first : run cellHead (pack [ty,idx]) = ty := (headTailOfCell (cellAt ty (pack [idx]))).1
  have middle : run cellTail (pack [ty,idx]) = pack [idx] := (headTailOfCell (cellAt ty (pack [idx]))).2
  have second : run cellHead (pack [idx]) = idx := (headTailOfCell (cellAt idx (pack []))).1
  change run (field 0) (NumberedWindowPairAlgorithm.pair 1 (pack [ty,idx]) + 1) = ty ∧
    run (field 1) (NumberedWindowPairAlgorithm.pair 1 (pack [ty,idx]) + 1) = idx
  simp only [field,cursor,applyValue,outer,first,middle,second] <;> simp

private theorem leafAdmitted (s : Settings) (g : List Nat) {raw ty i : Nat}
    (read : unpackNode raw = some (1, [ty, i])) :
    admitted s g (intrinsicType raw) raw = (typeGuard s ty && (g[i]? == some ty)) := by
  have syn : (syntaxBits raw).1 = typeBit ty := by
    change (unpackNode raw).any (fun p => NumberedWindowSyntaxAlgorithm.termParts
      (fun q => ((NumberedWindowSyntaxAlgorithm.table raw).getD q (false, false)).1)
      (fun a => ((NumberedWindowSyntaxAlgorithm.table raw).getD a (false, false)).2) p.1 p.2) =
        typeBit ty
    rw [read]
    rfl
  have req : (requirements raw).1 = slot i ty := by
    change ((unpackNode raw).map (fun p => NumberedWindowLexicalAlgorithm.termParts
      (NumberedWindowLexicalAlgorithm.table raw) p.1 p.2)).getD default = slot i ty
    rw [read]
    rfl
  have rb : (rawBits s.window raw).1 = s.window.1.contains ty := by
    change (unpackNode raw).any (fun p => NumberedWindowAdmissionAlgorithm.termParts s.window
      (NumberedWindowAdmissionAlgorithm.table s.window raw) p.1 p.2) = s.window.1.contains ty
    rw [read]
    rfl
  have same : ((annotations raw).1 == (annotations raw).1) = true := beq_self_eq_true _
  have held : holds (fun k => g[k]?) (slot i ty) = (g[i]? == some ty) := by simp [holds, slot]
  change ((((syntaxBits raw).1 && ((annotations raw).1 == (annotations raw).1)) &&
      holds (fun k => g[k]?) (requirements raw).1) &&
    ((syntaxBits raw).1 && (rawBits s.window raw).1)) =
      ((typeBit ty && s.window.1.contains ty) && (g[i]? == some ty))
  rw [syn,same,req,held,rb]
  generalize typeBit ty = a
  generalize s.window.1.contains ty = b
  generalize (g[i]? == some ty) = c
  cases a <;> cases b <;> cases c <;> rfl

private theorem leafResult {raw ty i : Nat} (read : unpackNode raw = some (1, [ty, i])) :
    intrinsicType raw = ty := by
  change ((unpackNode raw).map (fun p => NumberedWindowAnnotationAlgorithm.termParts
      (NumberedWindowAnnotationAlgorithm.table raw) p.1 p.2)).getD 0 = ty
  rw [read]
  rfl

private theorem leafCalibration (s : Settings) (T : Program 1) (typeFit : TypeGuardCalibrated s T)
    (ctx : Nat) {raw ty i : Nat} (read : unpackNode raw = some (1, [ty, i])) :
    evaluate (boundWindowValue T) (ctx ::ᵥ raw ::ᵥ nil) = intrinsicWindow s ctx raw := by
  let xs := ctx ::ᵥ raw ::ᵥ nil
  have parse : evaluate contextParsed xs = evaluate parser (ctx ::ᵥ nil) := rfl
  have zero : evaluate (constantZero 2) xs = 0 := rfl
  have fieldsRead := fields read
  have typeGuardValue : evaluate (variableGuard T) xs = (typeGuard s ty).toNat := by
    change run (applyUnary T (field 0)) raw = _
    rw [applyValue,fieldsRead.1]
    exact typeFit ty
  have resultValue : evaluate variableResult xs = ty + 1 := by
    change run (applyUnary .succ (field 0)) raw = _
    rw [applyValue,fieldsRead.1]
    rfl
  have testValue : evaluate lexicalGuard xs = evaluate slotCheck (i ::ᵥ ctx ::ᵥ ty ::ᵥ nil) := by
    change evaluate slotCheck (List.Vector.ofFn (fun j =>
      evaluate ((![onRaw (field 1),.projection 0,onRaw (field 0)] : Fin 3 → Program 2) j) xs)) = _
    rw [vectorThree]
    change evaluate slotCheck (run (field 1) raw ::ᵥ ctx ::ᵥ run (field 0) raw ::ᵥ nil) = _
    rw [fieldsRead.1,fieldsRead.2]
  change evaluate (boundWindowValue T) xs = _
  rw [boundWindowValue,evalBranch,parse,zero,exact_ActualEncodedOutput ctx]
  cases fromContext : unpack ctx with
  | none => simp [encodeResult,fromContext,intrinsicWindow,packedWindow]
  | some g =>
    have window : packedWindow s ctx (intrinsicType raw) raw = admitted s g (intrinsicType raw) raw := by
      simp only [packedWindow,fromContext,Option.any_some]
    have expected : intrinsicWindow s ctx raw =
        if (typeGuard s ty && (g[i]? == some ty)) = true then ty + 1 else 0 := by
      change (if packedWindow s ctx (intrinsicType raw) raw = true then intrinsicType raw + 1 else 0) = _
      rw [window,leafAdmitted s g read,leafResult read]
    change (if numbersNumber g + 1 = 0 then 0 else _) = _
    rw [expected,if_neg (Nat.succ_ne_zero _),evalBranch,zero,resultValue,evalNormalize,boundWindowChecks,
      actualConjunctionEvaluation,typeGuardValue,testValue,packOfUnpack ctx fromContext,slotValue]
    generalize typeGuard s ty = a
    generalize (g[i]? == some ty) = b
    cases a <;> cases b <;> rfl

theorem exact_BoundFrontWindowCalibrated : BoundFrontWindowCalibrated := by
  intro s T base typeFit baseFit ctx raw
  change evaluate (branch (onRaw (header 1 2)) base (boundWindowValue T)) (ctx ::ᵥ raw ::ᵥ nil) =
    intrinsicWindow s ctx raw
  rw [evalBranch]
  change (if run (header 1 2) raw = 0 then _ else _) = _
  have bit : run (header 1 2) raw = 0 ∨ run (header 1 2) raw = 1 := by
    simp only [run,header,nodeGood]
    rw [actualConjunctionEvaluation]
    split <;> simp
  rcases bit with none | some
  · rw [if_pos none]
    exact baseFit ctx raw
  · obtain ⟨fields,parsed,arity⟩ := (exact_CoverHeaderUnpackNode 1 2 raw).mp some
    rcases fields with _ | ⟨ty, _ | ⟨i, _ | ⟨extra, rest⟩⟩⟩ <;> simp at arity
    rw [some,if_neg (by decide)]
    exact leafCalibration s T typeFit ctx parsed

#print axioms exact_BoundFrontWindowCalibrated

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackLexicalLeafNumericProofV1
