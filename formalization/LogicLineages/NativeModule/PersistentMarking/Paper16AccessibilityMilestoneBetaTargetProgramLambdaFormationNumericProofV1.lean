module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationEquationProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalWindowNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverLambdaLexicalPrecedingIntrinsicProof
import LogicLineages.PersistentMarking.NumberedWindowInternalCoverHeaderFieldsNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePairEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationNumericProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering ID1Completion
open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open InternalAcceptance (constantZero)
open InternalAcceptanceCalibrationProof (evalBranch evalNormalize actualConjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne vectorTwo exactPredecessorEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowScalarAlgorithm (Settings)
open NumberedWindowPairAlgorithm (pair)
open NumberedWindowAnnotationAlgorithm (arrow)
open NumberedWindowInternalSparseTypedRawTargets (packedWindow)
open NumberedWindowInternalAuxWindowMemoTargets (intrinsicWindow intrinsicType typeGuard)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (grammarTypeAt)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open NumberedWindowInternalCoverHeaderFieldsNumericProof (exact_CoverHeaderUnpackNode)
open NumberedWindowInternalCoverSelectedValidityTargets (header)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation compositeTwo)
open NumberedWindowInternalSparsePathEnvelope (run applyUnary field)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparsePair (fieldCons)
open NumberedWindowInternalSparsePairEvaluationProof (consValue)
open NumberedWindowInternalCoverTypeLeafIntrinsicTargets (onRaw leafTypeTest)
open NumberedWindowInternalCoverAuxApplicationsTargets (binary)
open NumberedWindowInternalChosenAuxMeasureCombine (callOne)
open NumberedWindowInternalCoverLambdaLexicalWindowTargets
open NumberedWindowInternalCoverLambdaLexicalWindowNumericProof (exact_LambdaLexicalFieldReads)
open NumberedWindowInternalCoverLambdaLexicalPrecedingIntrinsicProof (exact_CoverLambdaPrecedingIntrinsic)
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationTargetsV2
open Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationEquationProofV1
  (exact_LiteralLambdaWindowEquation)

private theorem listCode (xs : List Nat) : Encodable.encode xs = numbersNumber xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Encodable.encode_list_cons,Encodable.encode_nat,ih,numbersNumber,Nat.add_comm 1] <;> rfl

private theorem memberValue (ts : List Nat) (t : Nat) :
    run (.composition scratchMember ![literal 1 (Encodable.encode ts),.projection 0]) t =
      (ts.contains t).toNat := by
  let xs := t ::ᵥ nil
  let calls : Fin 2 → Program 1 := ![literal 1 (Encodable.encode ts),.projection 0]
  change evaluate scratchMember (List.Vector.ofFn (fun i => evaluate (calls i) xs)) = _
  rw [vectorTwo]
  change evaluate scratchMember (evaluate (literal 1 (Encodable.encode ts)) xs ::ᵥ t ::ᵥ nil) = _
  rw [literalEvaluation,exact_AllInputScratchMembership,listCode,numbersRoundTrip]
  congr 1
  apply Bool.eq_iff_iff.mpr
  change (ts.any (fun head => head == t)) = true ↔ ts.contains t = true
  rw [List.contains_iff_mem]
  exact ⟨fun h => by
    obtain ⟨x,mem,equal⟩ := List.any_eq_true.mp h
    rwa [eq_of_beq equal] at mem,
    fun h => List.any_eq_true.mpr ⟨t,h,by simp⟩⟩

private theorem oneValue {n : Nat} (P : Program 1) (Q : Program n) (xs : List.Vector Nat n) :
    evaluate (callOne P Q) xs = evaluate P (evaluate Q xs ::ᵥ nil) := by
  change evaluate P (List.Vector.ofFn (fun _ : Fin 1 => evaluate Q xs)) = _
  rw [vectorOne]

private theorem binaryValue {n : Nat} (P : Program 2) (a b : Program n) (xs : List.Vector Nat n) :
    evaluate (binary P a b) xs = evaluate P (evaluate a xs ::ᵥ evaluate b xs ::ᵥ nil) := by
  unfold binary
  rw [compositeTwo]

set_option maxHeartbeats 400000 in
theorem exact_LambdaFormationBaseFit : LambdaFormationBaseFit := by
  intro s B T grammar base type ctx raw
  let xs := ctx ::ᵥ raw ::ᵥ nil
  change evaluate (lambdaFormationBase s B T) xs = intrinsicWindow s ctx raw
  rw [lambdaFormationBase,evalBranch]
  change (if run (header 2 2) raw = 0 then evaluate B xs else
    evaluate (ID1Completion.InternalAcceptance.branch
      (GorbowVerifierNormalization.normalize (lambdaFormationDomain s T))
      (constantZero 2) (lambdaFormationBody s B T)) xs) = _
  by_cases yes : run (header 2 2) raw = 1
  · obtain ⟨fs,parse,len⟩ := (exact_CoverHeaderUnpackNode 2 2 raw).mp yes
    rcases fs with _ | ⟨dom,_ | ⟨child,_ | ⟨extra,rest⟩⟩⟩ <;> simp at len
    obtain ⟨first,second⟩ := exact_LambdaLexicalFieldReads parse
    let pushed := pair dom ctx+1
    let cod := intrinsicType child
    let arr := arrow dom cod
    have expected := exact_LiteralLambdaWindowEquation s ctx raw dom child parse
    change intrinsicWindow s ctx raw =
      (if typeGuard s dom && s.window.1.contains arr && packedWindow s pushed cod child
       then arr+1 else 0) at expected
    have domains : evaluate (onRaw (leafTypeTest s)) xs = (s.types.contains dom).toNat := by
      change run (grammarTypeAt s) (run (field 0) raw) = _
      rw [first]
      exact memberValue s.types dom
    have domType : evaluate (onRaw (applyUnary T (field 0))) xs = (typeGuard s dom).toNat := by
      change run (applyUnary T (field 0)) raw = _
      rw [applyValue,first,type dom]
    have push : evaluate lambdaLexicalPush xs = pushed := by
      rw [lambdaLexicalPush,binaryValue]
      change evaluate fieldCons (run (field 0) raw ::ᵥ ctx ::ᵥ nil) = _
      rw [first,consValue]
    have bodyValue : evaluate (lambdaOldBody s B T) xs = intrinsicWindow s pushed child := by
      rw [lambdaOldBody,binaryValue,push]
      change evaluate (precedingIntrinsic s B T) (pushed ::ᵥ run (field 1) raw ::ᵥ nil) = _
      rw [second,exact_CoverLambdaPrecedingIntrinsic s B T grammar base type pushed child]
    rw [yes,if_neg (by decide),evalBranch,evalNormalize,lambdaFormationDomain,actualConjunctionEvaluation,
      domains,domType,expected]
    cases domOk : typeGuard s dom with
    | false => simp [domOk,constantZero,evaluate]
    | true =>
      have inWindow : dom ∈ s.window.1 :=
        List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp domOk).2)
      have kMem : s.types.contains dom = true := List.contains_iff_mem.mpr (grammar dom inWindow)
      simp only [kMem,Bool.toNat_true,Nat.one_ne_zero,if_true,if_false,Bool.true_and]
      rw [lambdaFormationBody,evalBranch,bodyValue]
      cases childOk : packedWindow s pushed cod child with
      | false => simp [intrinsicWindow,cod,childOk,constantZero,evaluate]
      | true =>
        have result : intrinsicWindow s pushed child = cod+1 := by
          simp only [intrinsicWindow,show intrinsicType child = cod from rfl,childOk,if_true]
        have arrowValue : evaluate (lambdaArrowCode s B T) xs = arr := by
          rw [lambdaArrowCode,binaryValue,oneValue,bodyValue,result,exactPredecessorEvaluation]
          change evaluate fieldCons (run (field 0) raw ::ᵥ cod ::ᵥ nil) = _
          rw [first,consValue]
          rfl
        have arrMember : evaluate (lambdaFormationArrow s B T) xs = (s.window.1.contains arr).toNat := by
          rw [lambdaFormationArrow,oneValue,arrowValue]
          exact memberValue s.window.1 arr
        have arrResult : evaluate (lambdaLexicalResult s B T) xs = arr+1 := by
          rw [lambdaLexicalResult,oneValue,arrowValue]
          rfl
        rw [result,if_neg (Nat.succ_ne_zero _),lambdaFormationResult,evalBranch,evalNormalize,arrMember]
        cases mem : s.window.1.contains arr <;> simp [mem,arrResult,constantZero,evaluate]
  · have zero : run (header 2 2) raw = 0 := by
      have bits : run (header 2 2) raw = 0 ∨ run (header 2 2) raw = 1 := by
        unfold run header NumberedWindowInternalSparsePathEnvelope.nodeGood
        rw [actualConjunctionEvaluation]
        split <;> simp
      exact bits.resolve_right yes
    rw [if_pos zero]
    exact base ctx raw

#print axioms exact_LambdaFormationBaseFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaTargetProgramLambdaFormationNumericProofV1
