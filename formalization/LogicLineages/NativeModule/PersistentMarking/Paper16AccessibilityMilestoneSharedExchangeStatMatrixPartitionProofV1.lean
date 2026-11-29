module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionGeometryProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalScratchAppendOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenSyntaxProof (appendRename)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename parserRename)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserProofV2 (exact_MatrixScratchParser)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneSharedExchangeFAbsRelativeQueriesProofV1 (exact_OpenFAbsRelativeQueries)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionGeometryProofV1 (exact_OpenStatPartitionMapGeometry)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionTargetsV1
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (PhysicalStatBags)

attribute [local irreducible] programGraph

private theorem bagsRename {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}
    (src dst removed left right : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ f ∈ Γ, f.relabel j ∈ Δ) (bag : PhysicalStatBags B Γ src dst removed left right) :
    PhysicalStatBags B Δ (src.relabel j) (dst.relabel j) (removed.relabel j)
      (left.relabel j) (right.relabel j) := by
  constructor
  · simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel]
      using renameInto bag.sourcePermutation j Δ keep
  · simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel]
      using renameInto bag.targetPermutation j Δ keep
  · simpa only [orderRename,zRelabel] using renameInto bag.nonemptyRemoval j Δ keep

set_option Elab.async false in
set_option maxHeartbeats 300000 in
theorem exact_OpenStatMatrixPartitionImages : OpenStatMatrixPartitionImages := by
  intro M B α Γ arg depth beforeBase beforeTarget afterBase afterTarget src dst kept removed added
    joinedSource joinedTarget goal F baseParsed targetParsed baseColumn targetColumn bags left right use
  let source : Fin 7 → OTerm α := ![src,dst,kept,removed,added,joinedSource,joinedTarget]
  let tapes (slot : Fin 7) : Fin 3 → OTerm α := ![source slot,arg,depth]
  refine exact_OpenFAbsRelativeQueries 3 7 (fun _ => scratchMap F) B α Γ tapes goal ?_
  intro β j Δ image keep checked
  let source' : Fin 7 → OTerm β := ![src.relabel j,dst.relabel j,kept.relabel j,removed.relabel j,
    added.relabel j,joinedSource.relabel j,joinedTarget.relabel j]
  have slots : (fun i => (source i).relabel j) = source' := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun e => Fin.elim0 e))))))) i
  have maps : StatPartitionMapReports F B Δ (arg.relabel j) (depth.relabel j) source' image := by
    intro i
    change G B Δ (scratchMap F) (image i) ![source' i,arg.relabel j,depth.relabel j]
    have actual := checked i
    change G B Δ (scratchMap F) (image i)
      (fun k => ((![source i,arg,depth] : Fin 3 → OTerm α) k).relabel j) at actual
    simpa only [tripleInputsRename,congrFun slots i] using actual
  have b : D B Δ (parserGraph (suc (src.relabel j)) (beforeBase.relabel j)) := by
    simpa only [parserRename,sucRelabel] using renameInto baseParsed j Δ keep
  have t : D B Δ (parserGraph (suc (dst.relabel j)) (beforeTarget.relabel j)) := by
    simpa only [parserRename,sucRelabel] using renameInto targetParsed j Δ keep
  have baseRun : D B Δ (matrixColumnReport false M (arg.relabel j) (depth.relabel j)
      (beforeBase.relabel j) (afterBase.relabel j)) := by
    simpa only [matrixColumnReportRename] using renameInto baseColumn j Δ keep
  have targetRun : D B Δ (matrixColumnReport false M (arg.relabel j) (depth.relabel j)
      (beforeTarget.relabel j) (afterTarget.relabel j)) := by
    simpa only [matrixColumnReportRename] using renameInto targetColumn j Δ keep
  have baseImage := (exact_MatrixScratchParser M B β Δ (beforeBase.relabel j) (arg.relabel j) (depth.relabel j)
    (src.relabel j) (afterBase.relabel j) (image 0) (andI b baseRun)).1 (maps 0)
  have targetImage := (exact_MatrixScratchParser M B β Δ (beforeTarget.relabel j) (arg.relabel j) (depth.relabel j)
    (dst.relabel j) (afterTarget.relabel j) (image 1) (andI t targetRun)).1 (maps 1)
  have geometry := exact_OpenStatPartitionMapGeometry F B β Δ (arg.relabel j) (depth.relabel j) (src.relabel j)
    (dst.relabel j) (kept.relabel j) (removed.relabel j) (added.relabel j) (joinedSource.relabel j)
    (joinedTarget.relabel j) image (bagsRename src dst removed joinedSource joinedTarget j Δ keep bags)
    (by simpa only [appendRename] using renameInto left j Δ keep)
    (by simpa only [appendRename] using renameInto right j Δ keep) maps
  exact use β j Δ image keep baseImage targetImage maps geometry.1 geometry.2

#print axioms exact_OpenStatMatrixPartitionImages

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionProofV1
