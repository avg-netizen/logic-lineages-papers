module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportTargetsV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAtomCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAddressAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowTypingBitsChecks
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawTickNumericASTProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalApplicationStepPeelEvaluationSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

/-! Analysis of the physical numeric root discriminator and accepted
original raw tape under the exact installed validators. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalApplicationStepPeelEvaluationSupportProof (conjunctionEvaluation)
open InternalEqualityTestEvaluationProof (vectorOne vectorThree)
open NumberedWindowActualPairAlgorithmChecks (currentPair)
open NumberedWindowArithmeticAddressAlgorithmChecks (exact_ExactTypeGuard exact_ExactBinderView)
open NumberedWindowArithmeticAtomCodeChecks (exact_TyCodec exact_BinderCodec)
open NumberedWindowArithmeticBinderCode (encodeBinders decodeBinders)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarChecks (exact_GuardedExchange)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm decodeTerm)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticTyCode (encodeTy decodeTy)
open NumberedWindowAtomicRawStepFieldProof (unpackPacked)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack unpackNode)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof (literalEvaluation)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard ViewMatches)
open NumberedWindowInternalSparsePathAdvanceTargets (packedRaw)
open NumberedWindowInternalSparsePathEnvelope (run nodeGood)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (nodeArity)
open NumberedWindowInternalSparseRawFunctionFrameNumericASTProof (tape)
open NumberedWindowInternalSparseRawTick (rootTest rootCall)
open NumberedWindowInternalSparseRawTickNumericASTProof (rootOne actualRootValue)
open NumberedWindowInternalSparseRawTickTargets (ActualRoot)
open NumberedWindowScalarAlgorithm (admitted)
open NumberedWindowTypingBitsChecks (exact_FiniteWindowBit)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportTargetsV1
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)

private theorem viewIff (w tag arity : Nat) :
    ViewMatches (unpackNode w) tag arity = true ↔
      ∃ fields, unpackNode w = some (tag,fields) ∧ fields.length = arity := by
  cases h : unpackNode w with
  | none => simp [ViewMatches]
  | some node =>
    obtain ⟨k,fields⟩ := node
    simp [ViewMatches,Bool.and_eq_true,beq_iff_eq]

private theorem payloadFit (tag arity : Nat) :
    ActualRoot (fun _ w _ => ViewMatches (unpackNode w) tag arity) (guard tag arity) := by
  intro q w r
  unfold NumberedWindowInternalLiteralRootDispatchNumericProof.guard
  rw [evaluate,vectorOne]
  change run (nodeGood (literal 1 tag) arity) w = (ViewMatches (unpackNode w) tag arity).toNat
  have existsAt := nodeArity (literal 1 tag) arity w tag (literalEvaluation 1 tag (w ::ᵥ nil))
  cases value : ViewMatches (unpackNode w) tag arity with
  | true => exact existsAt.mpr ((viewIff w tag arity).mp value)
  | false =>
    have bits : run (nodeGood (literal 1 tag) arity) w = 0 ∨
        run (nodeGood (literal 1 tag) arity) w = 1 := by
      unfold run nodeGood
      rw [conjunctionEvaluation]
      split <;> simp
    apply bits.resolve_right
    intro h
    have rejected := (viewIff w tag arity).mpr (existsAt.mp h)
    rw [value] at rejected
    cases rejected

theorem exact_LabelRootPayloads : LabelRootPayloads := by
  intro tag arity ctx ty q w r held
  unfold rawRootAt at held
  rw [evaluate,vectorThree] at held
  change evaluate (InternalAcceptance.conjunction rootTest (rootCall (guard tag arity)))
    (tape q w r) ≠ 0 at held
  rw [conjunctionEvaluation] at held
  have verified : evaluate rootTest (tape q w r) = 1 ∧
      evaluate (rootCall (guard tag arity)) (tape q w r) = 1 := by
    by_contra invalid
    exact held (if_neg invalid)
  obtain ⟨payload,root⟩ := (rootOne q w r).mp verified.1
  have branch := verified.2
  rw [actualRootValue _ _ (payloadFit tag arity) q w r payload root] at branch
  have passed : ViewMatches (unpackNode payload) tag arity = true := by
    cases h : ViewMatches (unpackNode payload) tag arity <;> simp_all
  obtain ⟨fields,shape,arityEq⟩ := (viewIff payload tag arity).mp passed
  exact ⟨payload,fields,root,shape,arityEq⟩

private theorem binders (Γ : List Ty) : pack (Γ.map encodeTy) = encodeBinders Γ := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih => simp [pack,encodeBinders,ih,currentPair]

private theorem stableTick (p : NumberedWindowRawContextAlgorithm.RawRoot) (flag : Bool) (n : Nat) :
    NumberedWindowRawContextAlgorithm.iterate p n (flag,none) = (flag,none) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

private theorem acceptsEnvelope (p : NumberedWindowRawContextAlgorithm.RawRoot) (q w r payload : Nat)
    (envelope : unpackNode w = some (0,[payload]))
    (run : NumberedWindowRawContextAlgorithm.run p w q w r = true) : p q payload r = true := by
  cases w with
  | zero => cases envelope
  | succ w =>
    change (NumberedWindowRawContextAlgorithm.iterate p w
      (NumberedWindowRawContextAlgorithm.tick p (false,some (q,w+1,r)))).1 = true at run
    have first : NumberedWindowRawContextAlgorithm.tick p (false,some (q,w+1,r)) =
        (p q payload r,none) := by
      simp [NumberedWindowRawContextAlgorithm.tick,envelope]
    rw [first,stableTick] at run
    exact run

private theorem admittedDecodes (S : Spine.Signature) (K Γ : List Ty) (τ : Ty) (q : Nat)
    (h : admitted (fixed S K) (Γ.map encodeTy) (encodeTy τ) q = true) :
    ∃ Q : NTerm, q = encodeTerm Q ∧ InWindow S K (finiteC Γ) τ Q := by
  rw [(exact_GuardedExchange S K Γ τ).1 q] at h
  cases decoded : decodeTerm q with
  | none => simp [decoded] at h
  | some Q =>
    exact ⟨Q,((exact_TermCodec.1 q Q).mp decoded).symm,
      (exact_FiniteWindowBit S K Γ τ Q).mp (by simpa only [decoded,Option.any_some] using h)⟩

theorem exact_TypedRawLabelEndpoints : TypedRawLabelEndpoints := by
  intro S K cv tv ctx ty q w r payload contextFit typeFit raw scope envelope
  unfold scopedLabelTest at scope
  rw [conjunctionEvaluation] at scope
  have checked : evaluate (.composition cv ![.projection 0])
      (ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil) = 1 ∧
      evaluate (.composition tv ![.projection 1]) (ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil) = 1 := by
    by_contra no
    exact scope (if_neg no)
  have c := checked.1
  have t := checked.2
  rw [evaluate,vectorOne] at c t
  change evaluate cv (ctx ::ᵥ nil) = 1 at c
  change evaluate tv (ty ::ᵥ nil) = 1 at t
  rw [contextFit,exact_ExactBinderView] at c
  rw [typeFit,exact_ExactTypeGuard] at t
  obtain ⟨Γ,context⟩ : ∃ Γ, decodeBinders ctx = some Γ := by
    cases h : decodeBinders ctx with
    | none => simp [h] at c
    | some Γ => exact ⟨Γ,rfl⟩
  obtain ⟨τ,result⟩ : ∃ τ, decodeTy ty = some τ := by
    cases h : decodeTy ty with
    | none => simp [h] at t
    | some τ => exact ⟨τ,rfl⟩
  have ctxEq : ctx = pack (Γ.map encodeTy) := by
    rw [binders]
    exact ((exact_BinderCodec.1 ctx Γ).mp context).symm
  have typeEq : ty = encodeTy τ := ((exact_TyCodec.1 ty τ).mp result).symm
  let p := NumberedWindowConcreteCheckers.root S.entries (fixed S K)
  have window : NumberedWindowRawContextAlgorithm.windowStep p (admitted (fixed S K))
      (Γ.map encodeTy) (encodeTy τ) q w r = true := by
    simpa only [packedRaw,ctxEq,typeEq,unpackPacked,Option.any_some,NumberedWindowConcreteCheckers.step,p] using raw
  simp only [NumberedWindowRawContextAlgorithm.windowStep,NumberedWindowRawContextAlgorithm.raw,
    Bool.and_eq_true,and_assoc] at window
  obtain ⟨_,_,step,before,after⟩ := window
  obtain ⟨Q,hq,tq⟩ := admittedDecodes S K Γ τ q before
  obtain ⟨R,hr,tr⟩ := admittedDecodes S K Γ τ r after
  exact ⟨Γ,τ,Q,R,ctxEq,typeEq,hq,hr,tq,tr,acceptsEnvelope p q w r payload envelope step⟩

#print axioms exact_LabelRootPayloads
#print axioms exact_TypedRawLabelEndpoints

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportProofV1
