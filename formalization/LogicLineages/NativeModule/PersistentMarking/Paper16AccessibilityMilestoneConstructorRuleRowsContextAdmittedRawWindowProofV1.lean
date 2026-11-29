module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawLoopProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopCompilerProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticConcreteRulesProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowRootDispatchChecks
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowProofV1

open Spine NumberedWindowSyntax NumberedWindowDomain
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptance (conjunction)
open InternalEqualityTestEvaluationProof (vectorOne vectorThree)
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open NumberedWindowFieldAlgorithm (unpack)
open NumberedWindowRawContextAlgorithm (run raw windowStep)
open NumberedWindowConcreteCheckers (root step)
open NumberedWindowScalarAlgorithm (admitted)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowRootDispatchChecks (exact_RootDispatch)
open NumberedWindowArithmeticConcreteRulesProof (calibrated)
open NumberedWindowInternalSparseRawTickTargets (ActualRoot)
open NumberedWindowInternalSparsePathAdvanceTargets (packedRaw ActualRawCalibration)
open NumberedWindowInternalSparseTypedRaw
open NumberedWindowInternalSparseTypedRawTargets
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (AnnotationTypeFit)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesTargetsV1 (typedConstructorFrames)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFramesProofV1 (exact_TypedConstructorFrameEvaluation)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopTargetsV1 (typedRun)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawLoopCompilerProofV1 (exact_OwnTypedRawRun)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawLoopProofV1 (exact_AdmittedBoundedRawRun)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowSourceProofV1 (exact_FixedSourceAdmission)

private theorem selectOne (p : Program 1) (i : Fin 5) (v : List.Vector Nat 5) :
    evaluate (.composition p (fun _ : Fin 1 => .projection i)) v =
      evaluate p (v.get i ::ᵥ nil) := by
  change evaluate p (List.Vector.ofFn (fun _ : Fin 1 => v.get i)) = _
  rw [vectorOne]

private theorem selectThree (p : Program 3) (i j k : Fin 5) (v : List.Vector Nat 5) :
    evaluate (.composition p ![.projection i,.projection j,.projection k]) v =
      evaluate p (v.get i ::ᵥ v.get j ::ᵥ v.get k ::ᵥ nil) := by
  change evaluate p (List.Vector.ofFn (fun b : Fin 3 =>
    evaluate ((![.projection i,.projection j,.projection k] : Fin 3 → Program 5) b) v)) = _
  rw [vectorThree] <;> rfl

private theorem bitGate (p q : Program 5) (v : List.Vector Nat 5) (a b : Bool)
    (left : evaluate p v = a.toNat) (right : evaluate q v = b.toNat) :
    evaluate (conjunction p q) v = (a && b).toNat := by
  rw [conjunctionEvaluation,left,right]
  cases a <;> cases b <;> rfl

private theorem bitIndicator (b : Bool) : b.toNat = (if b then 1 else 0) := by
  cases b <;> rfl

private theorem atAdmittedEndpoints (S : Signature) (K : List Ty)
    (closed : DecisionSourceUniverse.Closed K) (Ann : Program 1) (fit : AnnotationTypeFit Ann)
    (ctx : List Nat) (ty q w r : Nat)
    (source : admitted (fixed S K) ctx ty q = true) (target : admitted (fixed S K) ctx ty r = true) :
    typedRun Ann (root S.entries (fixed S K)) w q w r =
      run (root S.entries (fixed S K)) w q w r := by
  obtain ⟨Q,encoding,sourceWindow⟩ := exact_FixedSourceAdmission S K ctx ty q source
  obtain ⟨R,targetCode,_⟩ := exact_FixedSourceAdmission S K ctx ty r target
  rw [← encoding,← targetCode]
  exact exact_AdmittedBoundedRawRun S K closed Ann fit _ (exact_RootDispatch S K _ (calibrated S K))
    w w (decodedBoundContext ctx) Q R sourceWindow

private theorem boundary (S : Signature) (K : List Ty)
    (closed : DecisionSourceUniverse.Closed K) (Ann : Program 1) (fit : AnnotationTypeFit Ann)
    (ctx ty q w r : Nat) :
    (((NumberedWindowSyntaxAlgorithm.syntaxBits q).1 && (NumberedWindowSyntaxAlgorithm.syntaxBits r).1 &&
      typedRun Ann (root S.entries (fixed S K)) w q w r) &&
      (packedWindow (fixed S K) ctx ty q && packedWindow (fixed S K) ctx ty r)) =
      packedRaw S.entries (fixed S K) ctx ty q w r := by
  cases decoded : unpack ctx with
  | none => simp [packedWindow,packedRaw,decoded]
  | some scope =>
    simp only [packedWindow,packedRaw,decoded,Option.any_some,step,windowStep,raw]
    cases source : admitted (fixed S K) scope ty q <;>
      cases target : admitted (fixed S K) scope ty r <;> simp [source,target]
    rw [atAdmittedEndpoints S K closed Ann fit scope ty q w r source target]

/-- Exact numerical agreement with the original packed window step, including
malformed input, with the constructor-typed loop installed in its own-run slot. -/
theorem exact_AdmittedRaw5Calibration : AdmittedRaw5Calibration := by
  intro S K closed Ann fit p other W V rootCal otherCal syntaxCal windowCal ctx ty q w r
  let s := fixed S K
  let v : List.Vector Nat 5 := ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil
  let sq := (NumberedWindowSyntaxAlgorithm.syntaxBits q).1
  let sr := (NumberedWindowSyntaxAlgorithm.syntaxBits r).1
  let runResult := typedRun Ann (root S.entries s) w q w r
  let aq := packedWindow s ctx ty q
  let ar := packedWindow s ctx ty r
  have sqOut : evaluate (sourceSyntax V) v = sq.toNat := by
    rw [sourceSyntax,selectOne]
    exact syntaxCal q
  have srOut : evaluate (destinationSyntax V) v = sr.toNat := by
    rw [destinationSyntax,selectOne]
    exact syntaxCal r
  have ownOut : evaluate (ownCheck p other) v = runResult.toNat := by
    rw [ownCheck,selectThree]
    exact exact_OwnTypedRawRun Ann _ p other rootCal otherCal q w r
  have aqOut : evaluate (sourceWindow W) v = aq.toNat := by
    rw [sourceWindow,selectThree]
    exact windowCal ctx ty q
  have arOut : evaluate (destinationWindow W) v = ar.toNat := by
    rw [destinationWindow,selectThree]
    exact windowCal ctx ty r
  have selected : evaluate (typedRaw5 p other W V) v =
      (((sq && sr) && runResult) && (aq && ar)).toNat :=
    bitGate _ _ v _ _ (bitGate _ _ v _ _ (bitGate _ _ v _ _ sqOut srOut) ownOut)
      (bitGate _ _ v _ _ aqOut arOut)
  change evaluate (typedRaw5 p other W V) v = if packedRaw S.entries s ctx ty q w r then 1 else 0
  rw [selected]
  exact (congrArg Bool.toNat (boundary S K closed Ann fit ctx ty q w r)).trans (bitIndicator _)

theorem exact_AdmittedConstructorRaw5 (S : Signature) (K : List Ty)
    (closed : DecisionSourceUniverse.Closed K) (Ann : Program 1) (fit : AnnotationTypeFit Ann)
    (p W : Program 3) (V : Program 1)
    (rootCal : ActualRoot (root S.entries (fixed S K)) p) (syntaxCal : ActualRawSyntax V)
    (windowCal : ActualPackedWindow (fixed S K) W) :
    ActualRawCalibration S.entries (fixed S K) (typedRaw5 p (typedConstructorFrames Ann) W V) :=
  exact_AdmittedRaw5Calibration S K closed Ann fit p (typedConstructorFrames Ann) W V rootCal
    (exact_TypedConstructorFrameEvaluation Ann) syntaxCal windowCal

#print axioms exact_AdmittedRaw5Calibration
#print axioms exact_AdmittedConstructorRaw5
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextAdmittedRawWindowProofV1
