module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericTargetsV1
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

/-! Correctly typed inputs select their original canonical slot address. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericProofV1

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
open Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericTargetsV1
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

private theorem selectTyped (W L : Program 3) (types : List Nat) (c ty q k : Nat)
    (listed : ty ∈ types)
    (right : evaluate W (c ::ᵥ ty ::ᵥ q ::ᵥ nil) = 1)
    (wrong : ∀ other ∈ types, other ≠ ty → evaluate W (c ::ᵥ other ::ᵥ q ::ᵥ nil) = 0)
    (least : evaluate L (c ::ᵥ ty ::ᵥ q ::ᵥ nil) = k+1) :
    evaluate (childAddress (guardedChildLeast W L) types) (c ::ᵥ q ::ᵥ nil) = packedAddress c ty k := by
  induction types with
  | nil => cases listed
  | cons t more ih =>
    by_cases e : t = ty
    · subst t
      have chosen : evaluate (guardedChildLeast W L) (c ::ᵥ ty ::ᵥ q ::ᵥ nil) = k+1 := by
        rw [exact_GuardedChildLeastEvaluation,right,if_pos rfl,least]
      rw [childAddress,evalBranch,evalTypedLeast,chosen,if_neg (Nat.succ_ne_zero k)]
      exact evalTypedAddress (guardedChildLeast W L) c ty q k chosen
    · have zero := wrong t List.mem_cons_self e
      have tail : ty ∈ more := by
        rcases List.mem_cons.mp listed with same | found
        · exact (e same.symm).elim
        · exact found
      rw [childAddress,evalBranch,evalTypedLeast,exact_GuardedChildLeastEvaluation,zero]
      simpa using ih tail (fun u h hu => wrong u (List.mem_cons_of_mem _ h) hu)

private theorem binders (Γ : List Ty) : pack (Γ.map encodeTy) = encodeBinders Γ := by
  induction Γ with
  | nil => rfl
  | cons t Γ ih => simp [pack,encodeBinders,ih,currentPair]

theorem exact_SlotSelectionOnWindow : SlotSelectionOnWindow := by
  intro S K Γ W L q closed typed windowFit leastFit
  let c := pack (Γ.map encodeTy)
  let t := encodeTy q.type
  let seed := encodeTerm q
  obtain ⟨k,_,least⟩ := exact_LeastCodeSpecification S K Γ q.type q closed typed
  have nativeLeast : evaluate L (c ::ᵥ t ::ᵥ seed ::ᵥ nil) = k+1 := by
    rw [leastFit]
    unfold packedLeast
    rw [show NumberedWindowFieldAlgorithm.unpack c = some (Γ.map encodeTy) from unpackPacked _]
    change encodeState (NumberedWindowScalarAlgorithm.least (fixed S K) (Γ.map encodeTy) t seed) = _
    rw [exact_LeastRepresentative S K Γ q.type seed,show NumberedWindowArithmeticTermCode.decodeTerm seed =
      some q from exact_TermCodec.2.1 q]
    simpa only [Option.bind_some,least.1,encodeState]
  have nativeWindow (σ : Ty) :
      evaluate W (c ::ᵥ encodeTy σ ::ᵥ seed ::ᵥ nil) = (finiteWindowBit S K Γ σ q).toNat := by
    rw [windowFit]
    unfold packedWindow
    rw [show NumberedWindowFieldAlgorithm.unpack c = some (Γ.map encodeTy) from unpackPacked _]
    change (NumberedWindowScalarAlgorithm.admitted (fixed S K) (Γ.map encodeTy) (encodeTy σ) seed).toNat = _
    rw [(exact_GuardedExchange S K Γ σ).1 seed,show NumberedWindowArithmeticTermCode.decodeTerm seed =
      some q from exact_TermCodec.2.1 q]
    rfl
  have right : evaluate W (c ::ᵥ t ::ᵥ seed ::ᵥ nil) = 1 := by
    rw [nativeWindow q.type, (exact_FiniteWindowBit S K Γ q.type q).mpr typed]
    rfl
  have wrong (u : Nat) (hu : u ∈ K.map encodeTy) (h : u ≠ t) :
      evaluate W (c ::ᵥ u ::ᵥ seed ::ᵥ nil) = 0 := by
    obtain ⟨σ,_,rfl⟩ := List.mem_map.mp hu
    rw [nativeWindow σ]
    cases e : finiteWindowBit S K Γ σ q with
    | false => rfl
    | true =>
      have other := (exact_FiniteWindowBit S K Γ σ q).mp e
      exact (h (congrArg encodeTy (annotation other.1).symm)).elim
  have out := selectTyped W L (K.map encodeTy) c t seed k
    (List.mem_map.mpr ⟨q.type,rootInWindow typed,rfl⟩) right wrong nativeLeast
  refine ⟨packedAddress c t k, ?_, out⟩
  have code : encodeAddress ⟨Γ,q.type,k⟩ = packedAddress c t k := by
    rw [encodeAddress,exact_ExactTaggedNodeCodec.1,← binders Γ]
    rfl
  simp only [slot,least.1,Option.map_some,code]

#print axioms exact_SlotSelectionOnWindow

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericProofV1
