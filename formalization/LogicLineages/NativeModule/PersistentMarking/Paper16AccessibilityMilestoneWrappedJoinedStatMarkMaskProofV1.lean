module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

/-! Frozen target SHA-256 b27f68ba5b01bfb0807537cc078e40fb9bed57a04aaf115ba3425bd27b8717f6. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalControlGraphSupportProof (compositionValue)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (statPartitionField statPartitionList)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (allStatRemoved)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem unaryOnTape (p : Program 1) (g : Program 3) (o x : OTerm α) (xs : Fin 3 → OTerm α)
    (report : D B Γ (unary p o x))
    (read : D B Γ (programGraph g x xs)) :
    D B Γ (programGraph (.composition p ![g]) o xs) := by
  apply compositionValue p ![g] o xs ![x] report
  intro i
  obtain rfl := Fin.eq_zero i
  exact read

theorem exact_OpenPhysicalStatMarkScan : OpenPhysicalStatMarkScan := by
  intro Decl B α Γ q payload r part kept removed added base target src dst ks rs ads left right pack shape reports hit
  let xs : Fin 3 → OTerm α := ![q,payload,r]
  let payloadPack := rawCons (numeral 4) (packedBody [part])
  let partPack := rawCons (numeral 0) (packedBody [kept,removed,added])
  have pFields := (packedNode (body := B) (Γ := Γ) (literal 1 4) (numeral 4) [part]
    (literalGraph 4 ![payloadPack])).2
  have fs := (packedNode (body := B) (Γ := Γ) (literal 1 0) (numeral 0) [kept,removed,added]
    (literalGraph 0 ![partPack])).2
  have partRead := exchangeImageUnaryTape (field 0) payloadPack payload part (pack.map symm) pFields.1
  have select : D B Γ (programGraph (frameSlot 0 1) part xs) :=
    onTape (field 0) 1 part xs partRead
  have observed (side : Fin 3) (raw code : OTerm α)
      (read : D B Γ (unary (field side.val) raw partPack))
      (decoded : D B Γ (unary parsedPayload code raw)) :
      D B Γ (programGraph (statPartitionList side) code xs) := by
    have rawRead := exchangeImageUnaryTape (field side.val) partPack part raw (shape.map symm) read
    exact unaryOnTape parsedPayload (statPartitionField side) code raw xs decoded
      (unaryOnTape (field side.val) (frameSlot 0 1) raw part xs rawRead select)
  have addedRun := observed 2 added ads fs.2.2.1 reports.addedList
  have removedRun := observed 1 removed rs fs.2.1 reports.removedList
  apply compositionRecover (allStatRemoved (statMarkPair Decl)) ![statPartitionList 2,statPartitionList 1]
    (suc z) xs ![ads,rs] hit
  exact fun i => Fin.cases addedRun (Fin.cases removedRun (fun j => Fin.elim0 j)) i

#print axioms exact_OpenPhysicalStatMarkScan

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskProofV1
