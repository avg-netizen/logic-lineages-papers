module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceConjunctionProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanProof

/-! Frozen target SHA-256 43fc323f469e53c9e7eed0402e19efc1a82d5103abf1055a446144abd60b911e. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (conjunction constantZero)
open ID1Completion.InternalAcceptanceConjunctionProof (conjunctionRecover constantZeroValue)
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalApplicationValidityStackAppend (append)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanProof (lessOfAcceptance)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andL andR)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem unaryOnTape (p : Program 1) (g : Program 3) (o x : OTerm α) (xs : Fin 3 → OTerm α)
    (run : D B Γ (unary p o x))
    (input : D B Γ (programGraph g x xs)) :
    D B Γ (programGraph (.composition p ![g]) o xs) := by
  apply compositionValue p ![g] o xs ![x] run
  intro i
  obtain rfl := Fin.eq_zero i
  exact input

private theorem binaryOnTape (p : Program 2) (g h : Program 3) (o x y : OTerm α) (xs : Fin 3 → OTerm α)
    (run : D B Γ (programGraph p o ![x,y]))
    (left : D B Γ (programGraph g x xs)) (right : D B Γ (programGraph h y xs)) :
    D B Γ (programGraph (.composition p ![g,h]) o xs) := by
  apply compositionValue p ![g,h] o xs ![x,y] run
  exact fun i => Fin.cases left (Fin.cases right (fun e => Fin.elim0 e)) i

private theorem binaryRead (p : Program 2) (g h : Program 3) (o x y : OTerm α) (xs : Fin 3 → OTerm α)
    (run : D B Γ (programGraph (.composition p ![g,h]) o xs))
    (left : D B Γ (programGraph g x xs)) (right : D B Γ (programGraph h y xs)) :
    D B Γ (programGraph p o ![x,y]) := by
  apply compositionRecover p ![g,h] o xs ![x,y] run
  exact fun i => Fin.cases left (Fin.cases right (fun e => Fin.elim0 e)) i

set_option maxHeartbeats 500000 in
theorem exact_OpenPhysicalStatBags : OpenPhysicalStatBags := by
  intro B α Γ q payload r f ann label base extras g target part kept removed added
    src dst ks rs ads left right source targetNode payloadNode partition reads accepted
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let sourcePack := labelOutput f ann (suc label) base extras
  let targetPack := markInput g target
  let payloadPack := rawCons (numeral 4) (packedBody [part])
  let partitionPack := rawCons (numeral 0) (packedBody [kept,removed,added])
  have sourceFields := (packedNode (body := B) (Γ := Γ) (literal 1 5) (numeral 5)
    [f,ann,suc label,base,extras] (literalGraph 5 ![sourcePack])).2
  have targetFields := (packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4)
    [g,target] (literalGraph 4 ![targetPack])).2
  have payloadFields := (packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4)
    [part] (literalGraph 4 ![payloadPack])).2
  have partFields := (packedNode (body := B) (Γ := Γ) (literal 1 0) (numeral 0)
    [kept,removed,added] (literalGraph 0 ![partitionPack])).2
  have sourceRead := exchangeImageUnaryTape (field 3) sourcePack q base (source.map symm)
    sourceFields.2.2.2.1
  have targetRead := exchangeImageUnaryTape (field 1) targetPack r target (targetNode.map symm)
    targetFields.2.1
  have partRead := exchangeImageUnaryTape (field 0) payloadPack payload part (payloadNode.map symm)
    payloadFields.1
  have onPart : D B Γ (programGraph (frameSlot 0 1) part xs) :=
    onTape (field 0) 1 part xs partRead
  have fields (i : Fin 3) (raw code : OTerm α)
      (value : D B Γ (unary (field i.val) raw partitionPack))
      (decoded : D B Γ (unary parsedPayload code raw)) :
      D B Γ (programGraph (statPartitionList i) code xs) := by
    have read := exchangeImageUnaryTape (field i.val) partitionPack part raw (partition.map symm) value
    exact unaryOnTape parsedPayload (statPartitionField i) code raw xs decoded
      (unaryOnTape (field i.val) (frameSlot 0 1) raw part xs read onPart)
  have sourceList : D B Γ (programGraph statSourceList src xs) :=
    unaryOnTape parsedPayload (frameSlot 3 0) src base xs reads.source (onTape (field 3) 0 base xs sourceRead)
  have targetList : D B Γ (programGraph statTargetList dst xs) :=
    unaryOnTape parsedPayload (frameSlot 1 2) dst target xs reads.targetList (onTape (field 1) 2 target xs targetRead)
  have keptList := fields 0 kept ks partFields.1 reads.keptList
  have removedList := fields 1 removed rs partFields.2.1 reads.removedList
  have addedList := fields 2 added ads partFields.2.2.1 reads.addedList
  have sourceAppend : D B Γ (programGraph (statPartitionAppend 1) left xs) :=
    binaryOnTape append (statPartitionList 0) (statPartitionList 1) left ks rs xs
      reads.leftAppend keptList removedList
  have targetAppend : D B Γ (programGraph (statPartitionAppend 2) right xs) :=
    binaryOnTape append (statPartitionList 0) (statPartitionList 2) right ks ads xs
      reads.rightAppend keptList addedList
  have all := conjunctionRecover statSourcePermutation (conjunction statTargetPermutation statRemovedNonempty)
    xs accepted
  have tail := conjunctionRecover statTargetPermutation statRemovedNonempty xs (andR all)
  have sourcePerm := binaryRead permutation statSourceList (statPartitionAppend 1) (suc z) src left xs
    (andL all) sourceList sourceAppend
  have targetPerm := binaryRead permutation statTargetList (statPartitionAppend 2) (suc z) dst right xs
    (andL tail) targetList targetAppend
  have nonempty := binaryRead ltTest (constantZero 3) (statPartitionList 1) (suc z) z rs xs
    (andR tail) (constantZeroValue xs) removedList
  exact ⟨sourcePerm,targetPerm,lessOfAcceptance z rs nonempty⟩

#print axioms exact_OpenPhysicalStatBags

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsProofV1
