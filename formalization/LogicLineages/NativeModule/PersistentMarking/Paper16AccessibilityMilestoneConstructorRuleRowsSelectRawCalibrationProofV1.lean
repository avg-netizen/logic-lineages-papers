module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectCalibrationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAddressAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAtomCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticRawWitnessCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticSelectChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowTypingBitsChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawCalibrationProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch actualConjunctionEvaluation)
open NumberedWindowApplicationDomainProof (annotation)
open NumberedWindowArithmeticAddressAlgorithmChecks (exact_ExactBinderView)
open NumberedWindowArithmeticAtomCodeChecks (exact_BinderCodec)
open NumberedWindowArithmeticBinderCode (encodeBinders decodeBinders)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticMarkRootTargets (rootOn)
open NumberedWindowArithmeticPathCheckBits (between)
open NumberedWindowArithmeticRawRootCode (encodeFlag encodeRoot)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowArithmeticRawWitnessCodeChecks (exact_RawRootWitnessCodec)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticSelectChecks (exact_ExactSelectRoot)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowFieldAlgorithm (packNode unpackNode unpack)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalSparsePathAdvanceTargets (packedRaw)
open NumberedWindowAtomicRawStepFieldProof (codeOfNode)
open NumberedWindowPairAlgorithm (decode)
open NumberedWindowRawWitnessRootBits (rootBit resultBit)
open NumberedWindowRootDispatchAlgorithm (flagView)
open NumberedWindowSyntax (NTerm NArgs applications ownerCopies)
open NumberedWindowTypingBitsChecks (exact_LiteralTermEquality)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1
  (exact_LabelRootPayloads exact_TypedRawLabelEndpoints)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectCalibrationProofV1 (exact_SelectOnOriginalSource)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)
open Spine (ArrowPrefix)

private theorem nodeCode (n tag : Nat) (fields : List Nat)
    (view : unpackNode n = some (tag,fields)) : n = packNode tag fields :=
  codeOfNode view

private theorem flagEncoded (n : Nat) (extra : Bool) (held : flagView n = some extra) :
    n = encodeFlag extra := by
  cases extra <;> rcases n with _ | _ | n <;> simp [flagView,encodeFlag] at held ⊢

private theorem selectData (S : Spine.Signature) (K : List Ty) (extra : Bool) (index : Nat)
    (domains : List Ty) (q r : NTerm)
    (accepted : rootOn S K (.select extra index domains) (encodeTerm q) (encodeTerm r) = true) :
    ∃ f τ k bs es a, q = .numbered f τ (k+1) bs es ∧
      (if extra then es else bs).get index = some a ∧ a.type = ArrowPrefix domains τ ∧
      applications a (ownerCopies f k bs es domains) = some r := by
  simp only [rootOn,between,exact_TermCodec.2.1,exact_RawRootWitnessCodec.2.1] at accepted
  cases q <;> simp only [rootBit,Bool.false_eq_true] at accepted
  rename_i f τ label bs es
  cases label with
  | zero => cases accepted
  | succ k =>
    cases got : (if extra then es else bs).get index with
    | none => simp [rootBit,got] at accepted
    | some a =>
      simp only [rootBit,got,Bool.and_eq_true,decide_eq_true_eq] at accepted
      obtain ⟨asType,value⟩ := accepted
      cases result : applications a (ownerCopies f k bs es domains) with
      | none => simp [resultBit,result] at value
      | some answer =>
        have equal : answer = r := (exact_LiteralTermEquality answer r).mp (by simpa only [resultBit,result] using value)
        exact ⟨f,τ,k,bs,es,a,rfl,got,asType,result.trans (congrArg some equal)⟩

theorem exact_NumericSelectCheck : NumericSelectCheck := by
  intro S K cv tv i W L H Q closed cvFit tvFit iFit wFit lFit hFit rank base ctx ty q w r xs
    accepted scope triggered
  obtain ⟨payload,fields,envelope,rule,len⟩ := exact_LabelRootPayloads 2 3 ctx ty q w r triggered
  obtain ⟨Γ,τ,q₀,r₀,ctxEq,tyEq,qEq,rEq,qTyped,rTyped,leaf⟩ :=
    exact_TypedRawLabelEndpoints S K cv tv ctx ty q w r payload cvFit tvFit accepted scope envelope
  rcases fields with _ | ⟨flag,_ | ⟨index,_ | ⟨binder,_ | ⟨_,_⟩⟩⟩⟩ <;> simp at len
  have original : (flagView flag).any (fun extra =>
      ((decodeBinders binder).map (List.map NumberedWindowArithmeticTyCode.encodeTy)).any
        (fun domains => NumberedWindowSelectAlgorithm.select extra index domains q r)) = true := by
    have direct : (flagView flag).any (fun extra =>
        (NumberedWindowAddressAlgorithm.contextView binder).any
          (fun domains => NumberedWindowSelectAlgorithm.select extra index domains q r)) = true := by
      simpa only [NumberedWindowConcreteCheckers.root,NumberedWindowRootDispatchAlgorithm.check,
        rule,Option.any_some,NumberedWindowRootDispatchAlgorithm.parts,
        NumberedWindowRootDispatchAlgorithm.fixed] using leaf
    rw [exact_ExactBinderView binder] at direct
    exact direct
  cases flagRead : flagView flag with
  | none => simp [flagRead] at original
  | some extra =>
    cases bindRead : decodeBinders binder with
    | none => simp [flagRead,bindRead] at original
    | some domains =>
      simp only [flagRead,bindRead,Option.map_some,Option.any_some,qEq,rEq] at original
      have actual : rootOn S K (.select extra index domains) (encodeTerm q₀) (encodeTerm r₀) = true := by
        rw [← exact_ExactSelectRoot S K extra index domains]
        exact original
      obtain ⟨f,oldType,k,bs,es,a,rfl,picked,pickType,result⟩ :=
        selectData S K extra index domains q₀ r₀ actual
      have sameType : oldType = τ := annotation qTyped.1
      subst oldType
      have binderCode : binder = encodeBinders domains := ((exact_BinderCodec.1 binder domains).mp bindRead).symm
      have rawW : w = encodeWitness (.root (.select extra index domains)) := by
        rw [nodeCode w 0 [payload] envelope, nodeCode payload 2 [flag,index,binder] rule,
          flagEncoded flag extra flagRead,binderCode,encodeWitness,exact_ExactTaggedNodeCodec.1,
          encodeRoot,exact_ExactTaggedNodeCodec.1]
      dsimp only [xs]
      rw [ctxEq,tyEq,qEq,rEq,rawW]
      exact exact_SelectOnOriginalSource S K Γ i W L H Q f τ k bs es extra index domains a r₀
        closed iFit wFit lFit hFit rank base qTyped rTyped picked pickType result

theorem exact_SelectRawCalibration : SelectRawCalibration := by
  intro S K cv tv i W L H Q raw closed cvFit tvFit iFit wFit lFit hFit rank base fit ctx ty q w r
  let xs := ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil
  have old := fit ctx ty q w r
  change evaluate raw xs = _ at old
  change evaluate (selectRaw cv tv (compiledSelect i L (guardedChildLeast W L) K Q H) raw) xs = _
  rw [selectRaw,evalBranch]
  by_cases scope : evaluate (scopedLabelTest cv tv) xs = 0
  · rw [if_pos scope]
    exact old
  · rw [if_neg scope,actualConjunctionEvaluation]
    cases success : packedRaw S.entries (fixed S K) ctx ty q w r with
    | false => simp [success] at old ⊢; simp [old]
    | true =>
      have gate : evaluate (branch (rawRootAt 2 3) (literal 5 1)
          (compiledSelect i L (guardedChildLeast W L) K Q H)) xs = 1 := by
        rw [evalBranch,literalEvaluation]
        split
        · rfl
        · exact exact_NumericSelectCheck S K cv tv i W L H Q closed cvFit tvFit iFit wFit lFit hFit
            rank base ctx ty q w r success scope ‹_›
      simp [success] at old ⊢
      simp [old,gate]

#print axioms exact_NumericSelectCheck
#print axioms exact_SelectRawCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawCalibrationProofV1
