module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericProofV1
import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticFieldAlgorithmChecks
import LogicLineages.PersistentMarking.NumberedWindowAtomicRawStepFieldProof
import LogicLineages.PersistentMarking.NumberedWindowInternalFunctionalRawUnionNumericProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalEqualityTestEvaluationProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionProofV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalEqualityTestEvaluationProof (vectorOne vectorTwo)
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticClassAddress (encodeAddress)
open NumberedWindowArithmeticFieldAlgorithmChecks (exact_ExactTaggedNodeCodec)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticRawRootCode (encodeRoot encodeReplacement)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowArithmeticWitnessListCode (encodeTermList encodeListOf)
open NumberedWindowAtomicRawStepFieldProof (unpackPacked)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack packNode unpack)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFunctionalRawUnionNumericProof (exact_ParsedPayloadOnList)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparsePathEnvelope (field run applyUnary)
open NumberedWindowInternalSparsePathEnvelopeArityEvaluationProof (applyValue)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowPrimitiveWitnessBits (ReplacementWitness)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesPackedProofV1 (fieldPacked)
open Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericProofV1 (exact_AddressSlotsOnSeeds)
open Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericTargetsV1 (mappedSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericProofV1 (exact_SlotSelectionOnWindow)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectPayloadField)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionTargetsV1

private theorem compOne {n : Nat} (p : Program 1) (a : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p ![a]) xs = run p (evaluate a xs) := by
  rw [evaluate,vectorOne] <;> rfl

private theorem compTwo {n : Nat} (p : Program 2) (a b : Program n) (xs : List.Vector Nat n) :
    evaluate (.composition p ![a,b]) xs = evaluate p (evaluate a xs ::ᵥ evaluate b xs ::ᵥ nil) := by
  rw [evaluate,vectorTwo] <;> rfl

private theorem termListCode (ls : List NTerm) : encodeTermList ls = pack (ls.map encodeTerm) := by
  induction ls with
  | nil => rfl
  | cons t tail ih =>
    change NumberedWindowPairAlgorithm.pair (encodeTerm t) (encodeTermList tail) + 1 =
      NumberedWindowPairAlgorithm.pair (encodeTerm t) (pack (tail.map encodeTerm)) + 1
    rw [ih]

theorem exact_StatPartitionField (Γ : List Ty) (τ : Ty) (q r : NTerm)
    (part : ReplacementWitness) (side : Fin 3) :
    evaluate (statPartField side) (literalStatTape Γ τ q r part) = encodeTermList (statPart part side) := by
  let xs := literalStatTape Γ τ q r part
  have outer : evaluate (selectPayloadField 0) xs = encodeReplacement part := by
    rw [selectPayloadField,compOne]
    change run (applyUnary (field 0) (field 0)) (encodeWitness (.root (.stat part))) = _
    rw [encodeWitness,exact_ExactTaggedNodeCodec.1,applyValue,fieldPacked]
    change run (field 0) (encodeRoot (.stat part)) = _
    rw [encodeRoot,exact_ExactTaggedNodeCodec.1,fieldPacked]
    rfl
  change evaluate (statPartField side) xs = _
  rw [statPartField,compOne,outer,encodeReplacement,exact_ExactTaggedNodeCodec.1,fieldPacked]
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => Fin.elim0 k))) side

private theorem slotNonzero (S : Spine.Signature) (K Γ : List Ty) (q : NTerm) (n : Nat)
    (observed : slot S K Γ q = some n) : n ≠ 0 := by
  obtain ⟨k,_,address⟩ := Option.map_eq_some_iff.mp observed
  rw [← address,encodeAddress,exact_ExactTaggedNodeCodec.1,packNode]
  exact Nat.succ_ne_zero _

private theorem mappedList (S : Spine.Signature) (K Γ : List Ty) (W L : Program 3) (ls : List NTerm)
    (closed : DecisionSourceUniverse.Closed K)
    (wFit : ActualPackedWindow (fixed S K) W) (lFit : ActualLeastCalibration (fixed S K) L)
    (typed : ∀ q ∈ ls, InWindow S K (finiteC Γ) q.type q) :
    ∃ codes, ls.map (slot S K Γ) = codes.map some ∧
      mappedSlots (guardedChildLeast W L) (K.map encodeTy) (pack (Γ.map encodeTy))
        (ls.map encodeTerm) = codes := by
  induction ls with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons q ls ih =>
    obtain ⟨a,chosen,value⟩ := exact_SlotSelectionOnWindow S K Γ W L q closed
      (typed q List.mem_cons_self) wFit lFit
    obtain ⟨codes,tail,mapping⟩ := ih (fun p found => typed p (List.mem_cons_of_mem q found))
    refine ⟨a::codes,by simp only [List.map_cons,chosen,tail],?_⟩
    have body : mappedSlots (guardedChildLeast W L) (K.map encodeTy) (pack (Γ.map encodeTy))
          ((q::ls).map encodeTerm) =
        a :: mappedSlots (guardedChildLeast W L) (K.map encodeTy) (pack (Γ.map encodeTy))
          (ls.map encodeTerm) := by
      simp [mappedSlots,value,slotNonzero S K Γ q a chosen]
    rw [body,mapping]

theorem exact_StatPartitionEvaluation : StatPartitionEvaluation := by
  intro S K Γ W L τ q r part side closed wFit lFit physicallyTyped
  let xs := literalStatTape Γ τ q r part
  let terms := statPart part side
  let seeds := terms.map encodeTerm
  let ctx := pack (Γ.map encodeTy)
  obtain ⟨codes,slots,mapped⟩ := mappedList S K Γ W L terms closed wFit lFit physicallyTyped
  refine ⟨codes,slots,?_⟩
  have physical := exact_StatPartitionField Γ τ q r part side
  have context : evaluate (.projection (0 : Fin 5)) xs = ctx := rfl
  have parsed : run parsedPayload (encodeTermList terms) = numbersNumber seeds := by
    rw [termListCode]
    exact exact_ParsedPayloadOnList _ _ (unpackPacked seeds)
  change evaluate (statPartScratch (guardedChildLeast W L) (K.map encodeTy) side) xs = _
  rw [statPartScratch,compTwo,context,compOne,physical,parsed,exact_AddressSlotsOnSeeds,mapped]

#print axioms exact_StatPartitionField
#print axioms exact_StatPartitionEvaluation

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionProofV1
