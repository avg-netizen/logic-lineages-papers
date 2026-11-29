module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPhysicalFuelTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatWitnessFuelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatStreamsEarlierProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunLiftOwnProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.GuardedSourceSyntaxProof

/-! Frozen target 472d9ebf7e66e624f968b7e785df03863c2a188b9f82872208b16f83431453d7. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPhysicalFuelProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight rightSuccessor strictWeakTrans)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalUnpairReverseBoundsArithmeticProof (weakTrans)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody rawConsRename unaryRename)
open NumberedWindowInternalSparseRawRunLiftOwnProof (headLess)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneCommonTupleStatWrappedFuelTargetsV1 (wrappedFuelLoop)
open Paper16AccessibilityMilestoneSharedExchangeContextStatPartitionFuelProofV1 (exact_OpenContextStatPartitionFuel)
open Paper16AccessibilityMilestoneSharedExchangeContextStatWitnessFuelProofV1 (exact_OpenContextStatWitnessFuel)
open Paper16AccessibilityMilestoneSharedExchangeContextStatPhysicalFuelTargetsV1
open Paper16AccessibilityMilestoneSharedExchangeStatReplayPayloadTargetsV1 (statReplayPart statReplayPayload)
open Paper16AccessibilityMilestoneWrappedJoinedStatPhysicalSourceProofV1 (moveStatShape)
open Paper16AccessibilityMilestoneWrappedJoinedStatReportScopeProofV1 (exact_OpenStatUnaryReports)
open Paper16AccessibilityMilestoneWrappedJoinedStatStreamsEarlierProofV1 (moveBagReads moveBags)

attribute [local irreducible] programGraph

theorem exact_OpenContextStatPhysicalFuel : OpenContextStatPhysicalFuel := by
  intro B α Γ q payload r f ann label base extras g target part kept removed added
    source destination ks rs ads left right n cap bound shape reads bags pk pr pa lq lr nc upper
  let goal := ltF (rootWitnessTerm (statReplayPayload kept removed added)) (suc bound)
  let inputs : Fin 5 → OTerm α := ![source,destination,ks,rs,ads]
  apply exact_OpenStatUnaryReports 5 poolLength B α Γ inputs goal
  intro β j Δ counts keep report
  let q' := q.relabel j
  let r' := r.relabel j
  let k' := kept.relabel j
  let d' := removed.relabel j
  let a' := added.relabel j
  let n' := n.relabel j
  let cap' := cap.relabel j
  have shape' := moveStatShape q payload r f ann label base extras g target part kept removed added j keep shape
  have lists := moveBagReads base target kept removed added source destination ks rs ads left right j keep reads
  have parts := moveBags source destination rs left right j keep bags
  have ppK := renameInto pk j Δ keep
  have ppR := renameInto pr j Δ keep
  have ppA := renameInto pa j Δ keep
  simp only [unaryRename,sucRelabel] at ppK ppR ppA
  have qBound := renameInto lq j Δ keep
  have rBound := renameInto lr j Δ keep
  have countBound := renameInto nc j Δ keep
  simp only [orderRename,sucRelabel] at qBound rBound countBound
  have full := renameInto upper j Δ keep
  rw [programRename,binaryInputsRename] at full
  have p := exact_OpenContextStatPartitionFuel B β Δ q' (payload.relabel j) r' (f.relabel j)
    (ann.relabel j) (label.relabel j) (base.relabel j) (extras.relabel j) (g.relabel j) (target.relabel j)
    (part.relabel j) k' d' a' (source.relabel j) (destination.relabel j) (ks.relabel j) (rs.relabel j)
    (ads.relabel j) (left.relabel j) (right.relabel j) (counts 0) (counts 1) (counts 2) (counts 3)
    (counts 4) n' cap' shape' lists parts ppK ppR ppA (report 0) (report 1) (report 2) (report 3)
    (report 4) qBound rBound countBound
  obtain ⟨literalR⟩ := shape'.ordinary
  obtain ⟨header⟩ := headLess (body := B) (Γ := Δ) (numeral 4) (packedBody [g.relabel j,target.relabel j])
  have inR : D B Δ (ltF (numeral 4) r') := ⟨orderRight _ (symm literalR) header⟩
  have tagBound : D B Δ (ltF (numeral 4) (suc cap')) :=
    rightSuccessor _ _ (strictWeakTrans _ _ _ inR (weakTrans r' n' cap' rBound countBound))
  have ready := exact_OpenContextStatWitnessFuel B β Δ (ks.relabel j) (rs.relabel j) (ads.relabel j)
    (counts 2) (counts 3) (counts 4) k' d' a' n' cap' (bound.relabel j) p.1 p.2.1 p.2.2
    (report 2) (report 3) (report 4) tagBound full
  simpa only [goal,orderRename,sucRelabel,rootWitnessTerm,statReplayPayload,statReplayPart,
    packedBody,rawConsRename,zRelabel,numeralRename,k',d',a'] using ready

#print axioms exact_OpenContextStatPhysicalFuel

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeContextStatPhysicalFuelProofV1
