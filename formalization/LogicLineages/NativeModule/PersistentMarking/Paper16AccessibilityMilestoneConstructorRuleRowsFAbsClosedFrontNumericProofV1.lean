module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFreshRootProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticExchangeAtomsChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRawWitnessLaws
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameNumericASTProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontNumericProofV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (conjunction)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch)
open ID1Completion.InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne)
open List.Vector
open NumberedWindowArithmeticExchangeAtomsChecks (exact_EncodedArguments)
open NumberedWindowArithmeticFreshRootProof (parse fabsExact)
open NumberedWindowArithmeticHeadCode (encodeHead)
open NumberedWindowArithmeticMarkRootTargets (rootOn)
open NumberedWindowArithmeticPathCheckBits (between)
open NumberedWindowArithmeticRawRootCodeProof (rootRound)
open NumberedWindowArithmeticSyntaxAlgorithmChecks (exact_ExactTermArgsGuards)
open NumberedWindowArithmeticTermCode (encodeTerm decodeTerm encodeArgs)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowBinderRootAlgorithm (fabs)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparseFieldParserNumericChecks (exact_ActualEncodedOutput)
open NumberedWindowInternalSparseFieldParserTargets (encodeResult)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (atSlot tape)
open NumberedWindowInternalSparseTypedRawTargets (ActualRawSyntax)
open NumberedWindowRawWitnessLaws (termEqTrue)
open NumberedWindowRawWitnessRootBits (rootBit)
open NumberedWindowRootDispatchAlgorithm (fixed parts)
open NumberedWindowSyntax (NTerm NArgs openNumbered)
open Paper16AccessibilityMilestoneBetaInstanceTransportSingletonNumericSupportProofV1 (exact_MatrixNumericField)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralProofV1 (exact_FAbsFrontLeafFit)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsLiteralTargetsV1 (fAbsFrontLeaf nonzeroBit)

private theorem sourceAndLambda (q r : Nat) (yes : fabs q r = true) :
    ∃ (f : Head) (d c : Ty) (l : Nat) (bs es : NArgs),
      q = encodeTerm (.numbered f (.arrow d c) (l+1) bs es) ∧
      r = encodeTerm (.lam d (openNumbered f d c l bs es)) := by
  let empty : Spine.Signature := ⟨[],by simp⟩
  rw [fabsExact empty [],rootOn,between,rootRound] at yes
  cases qRead : decodeTerm q with
  | none => simp [qRead] at yes
  | some qTerm =>
    cases rRead : decodeTerm r with
    | none => simp [qRead,rRead] at yes
    | some rTerm =>
      have qEq := ((exact_TermCodec.1 q qTerm).mp qRead).symm
      have rEq := ((exact_TermCodec.1 r rTerm).mp rRead).symm
      simp only [qRead,rRead] at yes
      cases qTerm with
      | numbered f τ l bs es =>
        cases τ with
        | ground => simp [rootBit] at yes
        | arrow d c =>
          cases l with
          | zero => simp [rootBit] at yes
          | succ l =>
            have selected : rTerm = .lam d (openNumbered f d c l bs es) :=
              ((termEqTrue _ _).mp yes).symm
            exact ⟨f,d,c,l,bs,es,qEq,rEq.trans (congrArg encodeTerm selected)⟩
      | _ => simp [rootBit] at yes

private theorem evalOne {n : Nat} (p : Program 1) (f : Fin 1 → Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p f) xs = run p (evaluate (f 0) xs) := by
  rw [evaluate,vectorOne]
  rfl

private theorem additionalChecks (V : Program 1) (vFit : ActualRawSyntax V)
    (f : Head) (d c : Ty) (l : Nat) (bs es : NArgs) (cert : Nat) :
    let q := encodeTerm (.numbered f (.arrow d c) (l+1) bs es)
    let body := openNumbered f d c l bs es
    let r := encodeTerm (.lam d body)
    let xs := tape q cert r
    evaluate (nonzeroBit fAbsSourceExtras) xs = 1 ∧ evaluate (fAbsBodyTyped V) xs = 1 := by
  intro q body r xs
  have parent : evaluate (frameSlot 4 0) xs = encodeArgs es := by
    rw [frameSlot,atSlot]
    exact exact_MatrixNumericField q 5 4 [encodeHead f,encodeTy (.arrow d c),l+1,encodeArgs bs,encodeArgs es]
      (parse _) (by simp)
  have parsed : evaluate fAbsSourceExtras xs ≠ 0 := by
    rw [fAbsSourceExtras,evalOne,Matrix.cons_val_zero,parent,run,exact_ActualEncodedOutput,exact_EncodedArguments]
    simp [encodeResult]
  have leaf : evaluate (frameSlot 1 2) xs = encodeTerm body := by
    rw [frameSlot,atSlot]
    exact exact_MatrixNumericField r 2 1 [encodeTy d,encodeTerm body] (parse _) (by simp)
  constructor
  · rw [nonzeroBit,evalBranch,if_neg parsed,literalEvaluation]
  · rw [fAbsBodyTyped,evalOne,Matrix.cons_val_zero,leaf,run,vFit,exact_ExactTermArgsGuards]
    change (decodeTerm (encodeTerm body)).isSome.toNat = 1
    rw [exact_TermCodec.2.1]
    rfl

theorem exact_FAbsClosedFrontFit : FAbsClosedFrontFit := by
  intro V vFit entries heads leaves fit tag q cert r fs shape
  have retained := exact_FAbsFrontLeafFit entries heads leaves fit
  by_cases active : tag = 5
  · subst tag
    rw [fAbsClosedFrontLeaf,if_pos rfl,conjunctionEvaluation,retained 5 q cert r fs shape]
    cases fs with
    | nil =>
      change (if (fabs q r).toNat = 1 ∧
        evaluate (conjunction (nonzeroBit fAbsSourceExtras) (fAbsBodyTyped V)) (tape q cert r) = 1
          then 1 else 0) = (fabs q r).toNat
      cases root : fabs q r with
      | false => rfl
      | true =>
        obtain ⟨f,d,c,l,bs,es,rfl,rfl⟩ := sourceAndLambda q r root
        obtain ⟨parsed,body⟩ := additionalChecks V vFit f d c l bs es cert
        simp [conjunctionEvaluation,parsed,body]
    | cons a tl => rfl
  · rw [fAbsClosedFrontLeaf,if_neg active]
    exact retained tag q cert r fs shape

#print axioms exact_FAbsClosedFrontFit

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsClosedFrontNumericProofV1
