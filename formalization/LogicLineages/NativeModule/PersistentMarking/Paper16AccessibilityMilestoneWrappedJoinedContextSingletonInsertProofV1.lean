module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonInsertTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListRowsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListSyntaxProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalPullbackSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof

import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonInsertProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.GuardedSourceSyntaxProof (numeralRename)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalApplicationCertificateConstructors (graph2)
open ID1Completion.InternalListCodec (consCode)
open ID1Completion.InternalListCodecSupportProof (consGraph consGraphRename)
open ID1Completion.InternalOriginalOrderSyntaxProof (orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (sucRelabel zRelabel z)
open ID1Completion.InternalTagArithmeticSupportProof (refl)
open ID1Completion.SourceComputabilityCompletion.OriginalTypedArgumentObservationsAccumulatorQueryProof (binaryCases)
open NumberedWindowInternalDirectWitnessEnvelopeTargets (tripleTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalPullbackSyntaxProof (acceptsRename)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (unaryRename rawConsRename packedBodyRename)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListRowsProofV1 (nilData consData)
open Paper16AccessibilityMilestoneWrappedJoinedStatInsertedListSyntaxProofV1 (insertRename insertIntro)
open Paper16AccessibilityMilestoneWrappedJoinedContextSingletonInsertTargetsV1

attribute [local irreducible] programGraph

theorem exact_OpenContextSingletonInsert : OpenContextSingletonInsert := by
  intro path B α Γ seed added mapped removed removedKeys src dst childCert rowCap
    rawCell mappedCell pool member pathRun bound
  let row := tripleTerm 4 dst src childCert
  apply binaryCases consCode row z _
  intro β j Δ rows keep rowCell
  have raw := renameInto rawCell j Δ keep
  have mappedRead := renameInto mappedCell j Δ keep
  simp only [consGraphRename,zRelabel] at raw mappedRead
  have pool := renameInto pool j Δ keep
  simp only [unaryRename,sucRelabel] at pool
  have source := renameInto member j Δ keep
  rw [graphRename] at source
  have edge := renameInto pathRun j Δ keep
  rw [acceptsRename] at edge
  have limit := renameInto bound j Δ keep
  simp only [orderRename,sucRelabel,tripleTerm,rawConsRename,packedBodyRename,numeralRename,
    List.map_cons,List.map_nil] at limit
  have next := consData path (added.relabel j) (seed.relabel j) z (mapped.relabel j) z
    (removed.relabel j) (removedKeys.relabel j) (rowCap.relabel j) z z z z rows
    (dst.relabel j) (src.relabel j) (childCert.relabel j) raw mappedRead
    (by simpa only [graph2,row,tripleTerm,rawConsRename,packedBodyRename,numeralRename,
      List.map_cons,List.map_nil,zRelabel] using rowCell)
    pool source edge limit (nilData path z (removed.relabel j) (rowCap.relabel j) ⟨refl z⟩)
  rw [insertRename]
  exact insertIntro _ _ _ _ _ _ _ _ _ next

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonInsertProofV1

#print axioms LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedContextSingletonInsertProofV1.exact_OpenContextSingletonInsert
