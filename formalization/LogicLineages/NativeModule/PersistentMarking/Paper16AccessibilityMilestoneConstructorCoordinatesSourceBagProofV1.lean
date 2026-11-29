module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSourceBagTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticAllContextChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticExchangeAtomsChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticLeastClassChecks
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticScalarChecks
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof

/-! Exact representation of every finite constructor argument occurrence. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSourceBagProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedWindowArithmeticAllContextChecks (exact_AdmittedAddressBit)
open NumberedWindowArithmeticClassAddress (encodeAddress)
open NumberedWindowArithmeticExchangeAtomsChecks (exact_EncodedArguments)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticLeastClassChecks (exact_LeastCodeSpecification)
open NumberedWindowArithmeticScalarChecks (exact_ScalarAddress)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeArgs encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (Slots slot)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack packNode)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparsePathEnvelopeCellEvaluationProof (packOfUnpack)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowScalarAlgorithm (scalar)
open NumberedWindowSimulationData (classOf)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericTargetsV1 (mappedSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericProofV1 (exact_ConstructorBagOnFields)
open Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericProofV1 (exact_SlotSelectionOnWindow)
open Paper16AccessibilityMilestoneConstructorCoordinatesSourceBagTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)

private theorem sourceSlotValid (S : Spine.Signature) (K Γ : List Ty) (q : NTerm) (a : Nat)
    (closed : DecisionSourceUniverse.Closed K) (typed : InWindow S K (finiteC Γ) q.type q)
    (picked : slot S K Γ q = some a) :
    a ≠ 0 ∧ scalar (fixed S K) a = true := by
  obtain ⟨k,_,least⟩ := exact_LeastCodeSpecification S K Γ q.type q closed typed
  have address : encodeAddress ⟨Γ,q.type,k⟩ = a := by
    apply Option.some.inj
    simpa only [slot,least.1,Option.map_some] using picked
  constructor
  · rw [← address,encodeAddress,exact_ExactTaggedNodeCodec.1,packNode]
    exact Nat.succ_ne_zero _
  · rw [exact_ScalarAddress S K]
    apply (exact_AdmittedAddressBit S K a closed).mpr
    exact ⟨Γ,q.type,k,classOf ⟨q,typed⟩,address,⟨⟨q,typed⟩,rfl,least.1⟩⟩

private theorem allSourceSlots (S : Spine.Signature) (K Γ : List Ty) (W L : Program 3)
    (closed : DecisionSourceUniverse.Closed K) (windowFit : ActualPackedWindow (fixed S K) W)
    (leastFit : ActualLeastCalibration (fixed S K) L) (terms : List NTerm)
    (typed : ∀ q ∈ terms, InWindow S K (finiteC Γ) q.type q) :
    ∃ codes, terms.map (slot S K Γ) = codes.map some ∧
      mappedSlots (guardedChildLeast W L) (K.map encodeTy) (pack (Γ.map encodeTy))
        (terms.map encodeTerm) = codes ∧ codes.all (scalar (fixed S K)) = true := by
  induction terms with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons q terms next =>
    have qTyped := typed q List.mem_cons_self
    obtain ⟨a,pick,value⟩ := exact_SlotSelectionOnWindow S K Γ W L q closed qTyped windowFit leastFit
    obtain ⟨nonzero,accepted⟩ := sourceSlotValid S K Γ q a closed qTyped pick
    obtain ⟨codes,slots,mapped,all⟩ := next (fun r mem => typed r (List.mem_cons_of_mem _ mem))
    refine ⟨a::codes,?_,?_,?_⟩
    · simp only [List.map_cons,pick,slots]
    · have eq : mappedSlots (guardedChildLeast W L) (K.map encodeTy) (pack (Γ.map encodeTy))
          ((q :: terms).map encodeTerm) =
          a :: mappedSlots (guardedChildLeast W L) (K.map encodeTy) (pack (Γ.map encodeTy))
            (terms.map encodeTerm) := by
        simp [mappedSlots,value,nonzero]
      rw [eq,mapped]
    · simp [accepted,all]

theorem exact_ConstructorBagRepresentsSlots : ConstructorBagRepresentsSlots := by
  intro S K Γ args extras i W L x closed typed iFit WFit LFit context fields
  obtain ⟨codes,slots,mapped,all⟩ := allSourceSlots S K Γ W L closed WFit LFit args.toList typed
  have sourceFields : encodeArgs args = pack (args.toList.map encodeTerm) :=
    packOfUnpack (encodeArgs args) (exact_EncodedArguments args)
  have tested := exact_ConstructorBagOnFields i (scalar (fixed S K)) (guardedChildLeast W L)
    (K.map encodeTy) extras x (pack (Γ.map encodeTy)) (args.toList.map encodeTerm)
    iFit context (fields.trans sourceFields) (by rw [mapped]; exact all)
  refine ⟨codes,slots,?_⟩
  simpa only [mapped] using tested

#print axioms exact_ConstructorBagRepresentsSlots

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSourceBagProofV1
