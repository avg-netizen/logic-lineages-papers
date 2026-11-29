module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsFitProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (constantZero)
open InternalAcceptanceCalibrationProof (actualConjunctionEvaluation evalBranch evalNormalize)
open InternalEqualityTest (predecessor)
open InternalEqualityTestEvaluationProof (exactPredecessorEvaluation)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (vectorOne vectorTwo)
open NumberedWindowFieldAlgorithm (pack unpack)
open NumberedWindowLexicalAlgorithm (requirements holds typed)
open NumberedWindowAnnotationAlgorithm (annotations)
open NumberedWindowScalarAlgorithm (admitted)
open NumberedWindowInternalAuxWindowMemoTargets (IntrinsicWindowCalibrated intrinsicType intrinsicWindow)
open NumberedWindowInternalSparseTypedRawTargets (packedWindow ActualRawSyntax)
open NumberedWindowInternalSparseFieldParser (parser)
open NumberedWindowInternalSparseFieldParserTargets (encodeResult)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_ActualEncodedOutput)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (packOfUnpack)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalFitTargetsV1
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsTargetsV1 (requirementCheck)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalRequirementsFitProofV1
  (exact_PhysicalLexicalRequirementsFit)
open Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicTargetsV1

private theorem rawEval (P : Program 1) (ctx raw : Nat) :
    evaluate (atRawTerm P) (ctx ::ᵥ raw ::ᵥ nil) = evaluate P (raw ::ᵥ nil) := by
  change evaluate P (List.Vector.ofFn fun _ : Fin 1 => raw) = _
  rw [vectorOne]

private theorem ctxEval (P : Program 1) (ctx raw : Nat) :
    evaluate (atContext P) (ctx ::ᵥ raw ::ᵥ nil) = evaluate P (ctx ::ᵥ nil) := by
  change evaluate P (List.Vector.ofFn fun _ : Fin 1 => ctx) = _
  rw [vectorOne]

private theorem rawPayload (Req : Program 1) (ctx raw : Nat) :
    evaluate (requirementPayload Req) (ctx ::ᵥ raw ::ᵥ nil) =
      (evaluate Req (raw ::ᵥ nil)).pred := by
  change evaluate predecessor (List.Vector.ofFn fun _ : Fin 1 =>
    evaluate (atRawTerm Req) (ctx ::ᵥ raw ::ᵥ nil)) = _
  rw [vectorOne,rawEval,exactPredecessorEvaluation]

private theorem lexicalEvaluation (V Ann Adm Req : Program 1) (ctx raw : Nat) :
    evaluate (lexicalIntrinsicBase V Ann Adm Req) (ctx ::ᵥ raw ::ᵥ nil) =
      if evaluate V (raw ::ᵥ nil) = 1 ∧ evaluate Adm (raw ::ᵥ nil) = 1 ∧
        evaluate parser (ctx ::ᵥ nil) ≠ 0 ∧ evaluate Req (raw ::ᵥ nil) ≠ 0 ∧
        evaluate requirementCheck ((evaluate Req (raw ::ᵥ nil)).pred ::ᵥ ctx ::ᵥ nil) = 1
      then evaluate Ann (raw ::ᵥ nil) + 1 else 0 := by
  let xs := ctx ::ᵥ raw ::ᵥ nil
  have read :
      evaluate (checkedAtContext Req) xs =
        evaluate requirementCheck ((evaluate Req (raw ::ᵥ nil)).pred ::ᵥ ctx ::ᵥ nil) := by
    rw [checkedAtContext,evaluate,vectorTwo]
    change evaluate requirementCheck (evaluate (requirementPayload Req) xs ::ᵥ ctx ::ᵥ nil) = _
    rw [rawPayload]
  have output : evaluate (lexicalOwnType Ann) xs = evaluate Ann (raw ::ᵥ nil) + 1 := by
    change Nat.succ ((List.Vector.ofFn fun _ : Fin 1 => evaluate (atRawTerm Ann) xs).head) = _
    rw [vectorOne,rawEval]
    rfl
  have rawReport (p : Program 1) :
      evaluate (atRawTerm p) xs = evaluate p (raw ::ᵥ nil) := rawEval p ctx raw
  have parserReport : evaluate (atContext parser) xs = evaluate parser (ctx ::ᵥ nil) :=
    ctxEval parser ctx raw
  have zeroReport : evaluate (constantZero 2) xs = 0 := rfl
  have checkAdmission : evaluate (admittedAtRaw V Adm) xs =
      if evaluate V (raw ::ᵥ nil) = 1 ∧ evaluate Adm (raw ::ᵥ nil) = 1 then 1 else 0 := by
    unfold admittedAtRaw
    rw [actualConjunctionEvaluation 2 (atRawTerm V) (atRawTerm Adm) xs,rawReport,rawReport]
  change evaluate (lexicalIntrinsicBase V Ann Adm Req) xs = _
  simp only [lexicalIntrinsicBase,parsedOwnType,guardedOwnType,chosenOwnType,
    evalBranch,evalNormalize,checkAdmission,rawReport,parserReport,zeroReport,read,output]
  by_cases valid : evaluate V (raw ::ᵥ nil) = 1 <;>
    by_cases adm : evaluate Adm (raw ::ᵥ nil) = 1 <;>
    by_cases parsed : evaluate parser (ctx ::ᵥ nil) = 0 <;>
    by_cases req : evaluate Req (raw ::ᵥ nil) = 0 <;>
    by_cases held : evaluate requirementCheck ((evaluate Req (raw ::ᵥ nil)).pred ::ᵥ ctx ::ᵥ nil) = 1 <;>
    simp [valid,adm,parsed,req,held,Nat.pred_eq_sub_one]

set_option maxHeartbeats 640000 in
theorem exact_LexicalIntrinsicBaseFit : LexicalIntrinsicBaseFit := by
  intro s V Ann Adm Req syntaxFit annFit admFit reqFit ctx raw
  rw [lexicalEvaluation,syntaxFit,annFit,admFit,reqFit,exact_ActualEncodedOutput]
  unfold intrinsicWindow packedWindow intrinsicType
  cases parsed : unpack ctx with
  | none => simp [parsed,encodeResult]
  | some g =>
    have ctxEq := packOfUnpack ctx parsed
    generalize reqEq : (requirements raw).1 = need
    rcases need with ⟨good,need⟩
    cases good
    · simp [parsed,encodeResult,positiveRequirementCode,admitted,typed,reqEq,holds]
    · have checked := exact_PhysicalLexicalRequirementsFit g need
      rw [← ctxEq] at checked
      have payload : (positiveRequirementCode (true,need)).pred = requirementCode need := rfl
      rw [payload,checked]
      cases valid : (NumberedWindowSyntaxAlgorithm.syntaxBits raw).1 <;>
        cases adm : (NumberedWindowAdmissionAlgorithm.bits s.window raw).1 <;>
        cases slots : need.all (fun p => g[p.1]? == some p.2) <;>
        simp [parsed,encodeResult,positiveRequirementCode,admitted,typed,reqEq,
          holds,valid,adm,slots]

#print axioms exact_LexicalIntrinsicBaseFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportLexicalIntrinsicNumericProofV1
