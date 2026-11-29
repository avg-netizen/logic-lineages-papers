module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusReplaceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaLexicalGateNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (branch constantZero)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne)
open List.Vector
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowFieldAlgorithm (unpack)
open NumberedWindowInternalFreshProbeDispatchProgram (afterPredecessor predOne literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation predEvaluation)
open NumberedWindowInternalLiteralLambdaLexicalGateNumericProof (evalBinaryComposition)
open NumberedWindowInternalSparseFieldCell (cellHead cellTail)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_ActualEncodedOutput)
open NumberedWindowInternalSparseFieldParserTargets (encodeResult)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (cellAt headTailOfCell)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open NumberedWindowRawContextAlgorithm (focus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusProofV1 (exact_ContextFocusCalibration)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusReplaceProofV1 (exact_ContextFocusReplace)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus encodePair)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (nonzeroBit)

private theorem evalOne {n : Nat} (p : Program 1) (f : Fin 1 → Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p f) xs = run p (evaluate (f 0) xs) := by
  rw [evaluate,vectorOne]
  rfl

private theorem parsedRead (j : Fin 3) (xs : List.Vector Nat 3) :
    evaluate (focusParse j) xs = encodeResult (unpack (xs.get j)) := by
  rw [focusParse,evalOne,Matrix.cons_val_zero]
  change evaluate _ (xs.get j ::ᵥ nil) = _
  exact exact_ActualEncodedOutput (xs.get j)

private theorem parseBit (j : Fin 3) (xs : List.Vector Nat 3) :
    evaluate (nonzeroBit (focusParse j)) xs = (unpack (xs.get j)).isSome.toNat := by
  rw [nonzeroBit,evalBranch,parsedRead]
  change (if encodeResult (unpack (xs.get j)) = 0 then 0 else evaluate (literal 3 1) xs) = _
  rw [literalEvaluation]
  cases h : unpack (xs.get j) <;> simp [encodeResult,h]

private theorem memberAt (j : Fin 3) (pick : Program 1) (xs : List.Vector Nat 3)
    (fields : List Nat) (member : Nat) (decode : unpack (xs.get j) = some fields)
    (pair : run pick (evaluate contextFocus xs) = member) (occurs : member ∈ fields) :
    evaluate (focusMember j pick) xs = 1 := by
  rw [focusMember,evalBinaryComposition,evalOne,Matrix.cons_val_zero,pair]
  have decoded : evaluate (afterPredecessor (focusParse j)) xs = numbersNumber fields := by
    rw [afterPredecessor,evalOne]
    change run predOne (evaluate (focusParse j) xs) = _
    rw [parsedRead,decode]
    exact predEvaluation (numbersNumber fields + 1)
  rw [decoded,exact_AllInputScratchMembership,numbersRoundTrip]
  have hit : fields.any (fun h => h == member) = true :=
    List.any_eq_true.mpr ⟨member,occurs,by simp⟩
  simp [hit]

theorem exact_FocusMemberCalibration : FocusMemberCalibration := by
  intro i q r
  let xs : List.Vector Nat 3 := i ::ᵥ q ::ᵥ r ::ᵥ nil
  change evaluate focusChecked xs = evaluate contextFocus xs
  have valid : evaluate focusDecodable xs = ((unpack q).isSome && (unpack r).isSome).toNat := by
    rw [focusDecodable,conjunctionEvaluation,parseBit,parseBit]
    change (if (unpack q).isSome.toNat = 1 ∧ (unpack r).isSome.toNat = 1 then 1 else 0) = _
    cases unpack q <;> cases unpack r <;> rfl
  rw [focusChecked,evalBranch,valid]
  cases left : unpack q with
  | none => rfl
  | some qs =>
    cases right : unpack r with
    | none => rfl
    | some rs =>
      change evaluate (branch focusBothMembers (constantZero 3) contextFocus) xs = evaluate contextFocus xs
      have output : evaluate contextFocus xs = encodePair (focus i q r) := exact_ContextFocusCalibration i q r
      cases selected : focus i q r with
      | none =>
        rw [evalBranch,output,selected]
        simp [encodePair,constantZero,evaluate]
      | some chosen =>
        obtain ⟨a,b⟩ := chosen
        obtain ⟨front,tail,_,qa,rb⟩ := exact_ContextFocusReplace i q r a b qs rs left right selected
        rw [selected] at output
        have aHere : a ∈ qs := by rw [qa]; simp
        have bHere : b ∈ rs := by rw [rb]; simp
        have cell := headTailOfCell (cellAt a b)
        have fieldA : run cellHead (evaluate contextFocus xs) = a := by rw [output]; exact cell.1
        have fieldB : run cellTail (evaluate contextFocus xs) = b := by rw [output]; exact cell.2
        have hasLeft := memberAt 1 cellHead xs qs a left fieldA aHere
        have hasRight := memberAt 2 cellTail xs rs b right fieldB bHere
        rw [evalBranch]
        simp [focusBothMembers,conjunctionEvaluation,hasLeft,hasRight]

#print axioms exact_FocusMemberCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersNumericProofV1
