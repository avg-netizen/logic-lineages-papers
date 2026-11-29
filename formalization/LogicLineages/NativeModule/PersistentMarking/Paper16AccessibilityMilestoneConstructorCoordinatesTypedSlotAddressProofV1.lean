module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedSlotAddressTargetsV1
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticTermCodeChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowApplicationDomainProof
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowTypingBitsChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowActualPairAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicApplicationShapeNumericFieldsProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeDispatchProgramControlProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceCalibrationProof

/-! Direct numeric addresses at the type read on the original witness. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedSlotAddressProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion
open InternalAcceptanceCalibrationProof (evalBranch)
open InternalEqualityTestEvaluationProof (vectorThree)
open NumberedWindowActualPairAlgorithmChecks (currentPair)
open NumberedWindowApplicationDomainProof (annotation rootInWindow)
open NumberedWindowArithmeticBinderCode (encodeBinders)
open NumberedWindowArithmeticClassAddress (encodeAddress)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticLeastClass (finiteC leastCode)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowArithmeticScalarChecks (exact_GuardedExchange exact_LeastRepresentative)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTermCodeChecks (exact_TermCodec)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowAtomicPositiveTargets (packedAddress)
open NumberedWindowAtomicRawStepFieldProof (unpackPacked)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalAtomicApplicationShapeNumericFieldsProof (exactEmitters)
open NumberedWindowInternalFreshProbeDispatchProgram (afterPredecessor)
open NumberedWindowInternalFreshProbeDispatchProgramControlProof
  (compositeOne literalEvaluation predEvaluation)
open NumberedWindowInternalSparsePathAdvanceTargets (packedLeast encodeState)
open NumberedWindowInternalSparseTypedRawTargets (packedWindow)
open NumberedWindowTypingBits (finiteWindowBit)
open NumberedWindowTypingBitsChecks (exact_FiniteWindowBit)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedSlotAddressTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastProofV1 (exact_GuardedChildLeastEvaluation)

private theorem evaluateThree {n : Nat} (p : Program 3) (a b c : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p ![a,b,c]) xs =
      evaluate p (evaluate a xs ::ᵥ evaluate b xs ::ᵥ evaluate c xs ::ᵥ nil) := by
  rw [evaluate,vectorThree] <;> rfl

private theorem evalTypedLeast (L : Program 3) (c t q : Nat) :
    evaluate (typedChildLeast L t) (c ::ᵥ q ::ᵥ nil) = evaluate L (c ::ᵥ t ::ᵥ q ::ᵥ nil) := by
  rw [typedChildLeast,evaluateThree,literalEvaluation] <;> rfl

private theorem evalTypedAddress (L : Program 3) (c t q k : Nat)
    (chosen : evaluate L (c ::ᵥ t ::ᵥ q ::ᵥ nil) = k+1) :
    evaluate (typedChildAddress L t) (c ::ᵥ q ::ᵥ nil) = packedAddress c t k := by
  rw [typedChildAddress,evaluateThree,literalEvaluation,afterPredecessor,compositeOne,
    predEvaluation,evalTypedLeast,chosen]
  rw [show evaluate (.projection 0) (c ::ᵥ q ::ᵥ nil) = c from rfl]
  exact exactEmitters.1 c t k

private theorem binders (Γ : List Ty) : pack (Γ.map encodeTy) = encodeBinders Γ := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih => simp [pack,encodeBinders,ih,currentPair]

theorem exact_LeastOfTypedSeed (S : Spine.Signature) (K Γ : List Ty) (W L : Program 3)
    (τ : Ty) (q : NumberedWindowSyntax.NTerm)
    (closed : DecisionSourceUniverse.Closed K)
    (typed : NumberedWindowDomain.InWindow S K (finiteC Γ) τ q)
    (windowFit : NumberedWindowInternalSparseTypedRawTargets.ActualPackedWindow (fixed S K) W)
    (leastFit : NumberedWindowInternalSparsePathAdvanceTargets.ActualLeastCalibration (fixed S K) L) :
    ∃ k, leastCode S K Γ τ q = some k ∧
      evaluate L (pack (Γ.map encodeTy) ::ᵥ encodeTy τ ::ᵥ encodeTerm q ::ᵥ nil) = k+1 ∧
      evaluate W (pack (Γ.map encodeTy) ::ᵥ encodeTy τ ::ᵥ encodeTerm q ::ᵥ nil) = 1 := by
  let ctx := pack (Γ.map encodeTy)
  let ty := encodeTy τ
  let seed := encodeTerm q
  obtain ⟨k,_,least,_⟩ := exact_LeastCodeSpecification S K Γ τ q closed typed
  have original : NumberedWindowArithmeticTermCode.decodeTerm seed = some q := exact_TermCodec.2.1 q
  have context : NumberedWindowFieldAlgorithm.unpack ctx = some (Γ.map encodeTy) := unpackPacked _
  refine ⟨k,least,?_,?_⟩
  · rw [leastFit]
    unfold packedLeast
    rw [context]
    change encodeState (NumberedWindowScalarAlgorithm.least (fixed S K) (Γ.map encodeTy) ty seed) = _
    rw [exact_LeastRepresentative S K Γ τ seed,original]
    simpa only [Option.bind_some,least,encodeState]
  · rw [windowFit]
    unfold packedWindow
    rw [context]
    change (NumberedWindowScalarAlgorithm.admitted (fixed S K) (Γ.map encodeTy) ty seed).toNat = _
    rw [(exact_GuardedExchange S K Γ τ).1 seed,original,Option.any_some,(exact_FiniteWindowBit S K Γ τ q).mpr typed]
    rfl

theorem exact_ConstructorTypedChild : ExactConstructorTypedChild := by
  intro S K Γ W L τ q closed typed windowFit leastFit
  let ctx := pack (Γ.map encodeTy)
  let ty := encodeTy τ
  let seed := encodeTerm q
  obtain ⟨k,least,chosen,admitted⟩ := exact_LeastOfTypedSeed S K Γ W L τ q closed typed windowFit leastFit
  have passed : evaluate (guardedChildLeast W L) (ctx ::ᵥ ty ::ᵥ seed ::ᵥ nil) = k+1 := by
    rw [exact_GuardedChildLeastEvaluation,admitted,if_pos rfl,chosen]
  rw [evalTypedAddress (guardedChildLeast W L) ctx ty seed k passed]
  have code : encodeAddress ⟨Γ,τ,k⟩ = packedAddress ctx ty k := by
    rw [encodeAddress,exact_ExactTaggedNodeCodec.1,← binders Γ]
    rfl
  simp only [slot,annotation typed.1,least,Option.map_some,code]

#print axioms exact_LeastOfTypedSeed
#print axioms exact_ConstructorTypedChild

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedSlotAddressProofV1
