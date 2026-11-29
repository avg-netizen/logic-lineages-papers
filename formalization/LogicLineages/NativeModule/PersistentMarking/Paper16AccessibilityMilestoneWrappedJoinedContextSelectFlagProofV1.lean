module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextActualSelectTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalAtomicRefinementObjectEmitterProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenNodeProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalLessThanProof

/-! Frozen target 104a6b9c. -/

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFlagProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (compositionRecover)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalLessThan (ltTest)
open ID1Completion.InternalLessThanProof (lessOfAcceptance)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open NumberedWindowInternalAtomicRefinementObjectEmitterProof (literalGraph)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparsePathEnvelopeOpenNodeProof (packedNode)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameOpenReportsProof (onTape)
open Paper16AccessibilityMilestoneStructuralStackExchangeImageTapeProofV1 (exchangeImageUnaryTape)
open Paper16AccessibilityMilestoneWrappedJoinedContextActualSelectTargetsV1
open SourceComputabilityFormulaSupportProof (numeral)

attribute [local irreducible] programGraph

theorem exact_OpenPhysicalSelectFlagBound : OpenPhysicalSelectFlagBound := by
  intro B α Γ q payload r flag index domains shape checked
  let tape : Fin 3 → OTerm α := ![q,payload,r]
  let packed := rawCons (numeral 2) (packedBody [flag,index,domains])
  have fields := (packedNode (body := B) (Γ := Γ) (literal 1 2) (numeral 2)
    [flag,index,domains] (literalGraph 2 ![packed])).2
  have read : D B Γ (programGraph (frameSlot 0 1) flag tape) :=
    onTape (field 0) 1 flag tape
      (exchangeImageUnaryTape (field 0) packed payload flag (shape.map symm) fields.1)
  apply lessOfAcceptance flag (numeral 2)
  apply compositionRecover ltTest ![frameSlot 0 1,literal 3 2] (suc z) tape ![flag,numeral 2] checked
  intro i
  exact Fin.cases read (Fin.cases (literalGraph 2 tape) (fun j => Fin.elim0 j)) i

#print axioms exact_OpenPhysicalSelectFlagBound

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSelectFlagProofV1
