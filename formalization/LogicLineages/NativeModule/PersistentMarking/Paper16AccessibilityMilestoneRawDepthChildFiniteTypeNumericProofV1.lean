module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowAdmissionChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAnnotationChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipNumericChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! All-input preservation for the finite-result front.
Target SHA-256 `b954b1c9249a2f0a33f621b253d3133b135f19319bbbe3f15bd69703256871bd`. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeNumericProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open ID1Completion.InternalAcceptanceCalibrationProof (evalBranch evalNormalize)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalEqualityTestEvaluationProof (exactPredecessorEvaluation)
open NumberedMultisetNumeric (numbersNumber)
open NumberedMultisetNumericSupportProof (numbersRoundTrip)
open NumberedWindowAdmissionAlgorithm (bits)
open NumberedWindowAdmissionChecks (exact_DecodedAdmission)
open NumberedWindowAdmissionTargets (termGuard typesIn)
open NumberedWindowApplicationDomainProof (rootSupport)
open NumberedWindowArithmeticAnnotationChecks (exact_LiteralAnnotations)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (decodeTerm encodeTerm)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowFieldAlgorithm (unpack)
open NumberedWindowInternalAuxWindowMemoTargets (intrinsicType intrinsicWindow)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation compositeOne compositeTwo)
open NumberedWindowInternalSettingsGrammarGuardDefinitions (grammarTypeAt)
open NumberedWindowInternalSparseScratchMembership (scratchMember)
open NumberedWindowInternalSparseScratchMembershipNumericChecks (exact_AllInputScratchMembership)
open NumberedWindowInternalSparseTypedRawTargets (packedWindow)
open NumberedWindowScalarAlgorithm (Settings admitted)
open Paper16AccessibilityMilestoneRawDepthChildFiniteTypeTargetsV1

theorem exact_FixedIntrinsicResultSupported : FixedIntrinsicResultSupported := by
  intro S K ctx raw ty positive
  let s := fixed S K
  have good : packedWindow s ctx (intrinsicType raw) raw = true := by
    cases h : packedWindow s ctx (intrinsicType raw) raw
    · simp [intrinsicWindow, s, h] at positive
    · rfl
  have result : intrinsicType raw = ty := by simpa [intrinsicWindow, s, good] using positive
  cases hCtx : unpack ctx with
  | none => simp [packedWindow,hCtx] at good
  | some g =>
    have admittedRaw : admitted s g (intrinsicType raw) raw = true := by
      simpa only [packedWindow,hCtx,Option.any_some] using good
    have admits : (bits s.window raw).1 = true := (Bool.and_eq_true_iff.mp admittedRaw).2
    change (bits (NumberedWindowAdmissionTargets.window S K) raw).1 = true at admits
    rw [exact_DecodedAdmission S K raw] at admits
    cases parsed : decodeTerm raw with
    | none => simp [parsed] at admits
    | some Q =>
      have valid : termGuard S K Q = true := by simpa only [parsed, Option.any_some] using admits
      have support := (Bool.and_eq_true_iff.mp valid).1
      have contains : Q.type ∈ K :=
        of_decide_eq_true (List.all_eq_true.mp (show typesIn K _ = true from support) _ (rootSupport Q))
      have coded := (exact_TermCodec.1 raw Q).mp parsed
      have physical : intrinsicType raw = encodeTy Q.type := by
        unfold intrinsicType
        rw [← coded]
        exact exact_LiteralAnnotations.1 Q
      change ty ∈ K.map encodeTy
      exact List.mem_map.mpr ⟨Q.type, contains, physical.symm.trans result⟩

private theorem listCode (xs : List Nat) : Encodable.encode xs = numbersNumber xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Encodable.encode_list_cons,Encodable.encode_nat,ih,numbersNumber,Nat.add_comm 1]

private theorem grammarOne (s : Settings) (ty : Nat) (listed : ty ∈ s.types) :
    evaluate (grammarTypeAt s) (ty ::ᵥ nil) = 1 := by
  change evaluate (.composition scratchMember
    (Fin.cons (literal 1 (Encodable.encode s.types)) (Fin.cons (.projection 0) Fin.elim0)))
    (ty ::ᵥ nil) = 1
  rw [compositeTwo,literalEvaluation]
  change evaluate scratchMember (Encodable.encode s.types ::ᵥ ty ::ᵥ nil) = 1
  rw [exact_AllInputScratchMembership,listCode,numbersRoundTrip]
  have hit : (s.types.any (fun head => head == ty)) = true :=
    List.any_eq_true.mpr ⟨ty,listed,by simp⟩
  change (s.types.any (fun head => head == ty)).toNat = 1
  rw [hit] <;> rfl

theorem exact_FiniteResultBaseCalibration : FiniteResultBaseCalibration := by
  intro s base support original ctx raw
  change evaluate (.composition (finiteResultFilter s) (Fin.cons base Fin.elim0))
    (ctx ::ᵥ raw ::ᵥ nil) = intrinsicWindow s ctx raw
  rw [compositeOne,original ctx raw,finiteResultFilter,evalBranch,evalNormalize]
  generalize known : intrinsicWindow s ctx raw = out
  cases out with
  | zero => split <;> rfl
  | succ out =>
    have member := support ctx raw out known
    have check : evaluate (finiteResultCheck s) ((out + 1) ::ᵥ nil) =
        evaluate (grammarTypeAt s) (out ::ᵥ nil) := by
      change evaluate (.composition (grammarTypeAt s) (Fin.cons predecessor Fin.elim0))
        ((out + 1) ::ᵥ nil) = _
      rw [compositeOne,exactPredecessorEvaluation]
      rfl
    rw [check]
    change (if (if evaluate (grammarTypeAt s) (out ::ᵥ nil) = 1 then 1 else 0) = 0
      then 0 else out + 1) = out + 1
    rw [grammarOne s out member] <;> rfl

#print axioms exact_FixedIntrinsicResultSupported
#print axioms exact_FiniteResultBaseCalibration

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildFiniteTypeNumericProofV1
