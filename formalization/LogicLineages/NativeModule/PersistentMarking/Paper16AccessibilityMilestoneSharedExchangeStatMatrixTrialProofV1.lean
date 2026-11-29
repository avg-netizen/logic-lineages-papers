module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMarkedMatrixProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalPositiveUnfoldingSupportProof (formulaRelabelComposition)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z sucRelabel zRelabel)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (binaryInputsRename tripleInputsRename)
open NumberedWindowInternalSparseScratchMembershipOpenSyntaxProof (graphRename)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildProofV1 (matrixColumnReportRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneSharedExchangeMatrixScratchEntryProofV1 (exact_MatrixScratchEntryExactly)
open Paper16AccessibilityMilestoneSharedExchangeScratchMapMemberProofV1 (exact_OpenScratchMapMemberImage)
open Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageProofV1 (exact_OpenMatrixScratchMemberPreimage)
open Paper16AccessibilityMilestoneSharedExchangeStatMarkedMatrixProofV1 (exact_OpenStatMarkedMatrixImages)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialTargetsV1
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanProofV1 (exact_OpenStatRemovalScan)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (allStatRemoved)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α β : Type} {Γ : List (Formula α)}

private theorem moveMember (list x : OTerm α) (j : α → β) (Δ : List (Formula β))
    (keep : ∀ p ∈ Γ, p.relabel j ∈ Δ) (seen : D B Γ (memberGraph list x)) :
    D B Δ (memberGraph (list.relabel j) (x.relabel j)) := by
  simpa only [graphRename] using renameInto seen j Δ keep

private theorem chosenOwner (Decl : Program 1) (M : Program 3)
    (arg depth added removed mappedRemoved owner a imageAdded : OTerm α) (goal : Formula α)
    (fromAdded : D B Γ (memberGraph added a)) (fromRemoved : D B Γ (memberGraph removed owner))
    (pair : D B Γ (Accepted (statMarkPair Decl) owner a))
    (addedColumn : D B Γ (matrixColumnReport true M arg depth a imageAdded))
    (removeMap : D B Γ (programGraph (scratchMap (matrixScratchEntry M)) mappedRemoved ![removed,arg,depth]))
    (finish : ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (imageOwner : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      StatMatrixTrial Decl M B Δ (arg.relabel j) (depth.relabel j) (added.relabel j) (removed.relabel j)
        (mappedRemoved.relabel j) (owner.relabel j) (a.relabel j) imageOwner (imageAdded.relabel j) →
      D B Δ (goal.relabel j)) : D B Γ goal := by
  let F := matrixScratchEntry M
  apply programCases F ![arg,depth,owner] goal
  intro β j Δ imageOwner keep read
  let arg' := arg.relabel j
  let dep := depth.relabel j
  let removed' := removed.relabel j
  let mapped' := mappedRemoved.relabel j
  let old := owner.relabel j
  have entry : D B Δ (programGraph F imageOwner ![arg',dep,old]) := by
    simpa only [tripleInputsRename,arg',dep,old] using read
  have origin := moveMember removed owner j Δ keep fromRemoved
  have mapped : D B Δ (programGraph (scratchMap F) mapped' ![removed',arg',dep]) := by
    simpa only [programRename,tripleInputsRename,mapped',removed',arg',dep] using renameInto removeMap j Δ keep
  have occurrence := exact_OpenScratchMapMemberImage F B β Δ arg' dep removed' mapped'
    old imageOwner origin mapped entry
  have ownerColumn := (exact_MatrixScratchEntryExactly M B β Δ arg' dep old imageOwner).1 entry
  have last := renameInto addedColumn j Δ keep
  rw [matrixColumnReportRename] at last
  have originalPair : D B Δ (Accepted (statMarkPair Decl) old (a.relabel j)) := by
    simpa only [Accepted,programRename,binaryInputsRename,sucRelabel,zRelabel,old] using renameInto pair j Δ keep
  exact finish β j Δ imageOwner keep
    ⟨moveMember added a j Δ keep fromAdded, origin, occurrence, originalPair, ownerColumn, last⟩

set_option maxHeartbeats 430000 in
theorem exact_OpenStatMatrixTrialOrigins : OpenStatMatrixTrialOrigins := by
  intro Decl M B α Γ arg depth added removed mappedAdded mappedRemoved imageAdded goal F scan
    addMap removeMap imageMember finish
  refine exact_OpenMatrixScratchMemberPreimage M B α Γ arg depth added mappedAdded imageAdded
    goal addMap imageMember ?_
  intro β j Δ a keep fromAdded firstColumn
  have read : D B Δ (programGraph (allStatRemoved (statMarkPair Decl)) (suc z)
      ![added.relabel j,removed.relabel j]) := by
    simpa only [programRename,binaryInputsRename,sucRelabel,zRelabel] using renameInto scan j Δ keep
  refine exact_OpenStatRemovalScan (statMarkPair Decl) B β Δ (added.relabel j)
    (removed.relabel j) a (goal.relabel j) read fromAdded ?_
  intro γ k Θ owner stay selected accepted
  let ren := k ∘ j
  have all (p : Formula α) (mem : p ∈ Γ) : p.relabel ren ∈ Θ := by
    simpa only [ren,formulaRelabelComposition] using stay _ (keep p mem)
  have map : D B Θ (programGraph (scratchMap F) (mappedRemoved.relabel ren)
      ![removed.relabel ren,arg.relabel ren,depth.relabel ren]) := by
    simpa only [programRename,tripleInputsRename] using renameInto removeMap ren Θ all
  have fromAdded' : D B Θ (memberGraph (added.relabel ren) (a.relabel k)) := by
    simpa only [ren,Term.relabel_relabel] using moveMember (added.relabel j) a k Θ stay fromAdded
  have fromRemoved : D B Θ (memberGraph (removed.relabel ren) owner) := by
    simpa only [ren,Term.relabel_relabel] using selected
  have column : D B Θ (matrixColumnReport true M (arg.relabel ren) (depth.relabel ren)
      (a.relabel k) (imageAdded.relabel ren)) := by
    simpa only [matrixColumnReportRename,ren,Term.relabel_relabel] using renameInto firstColumn k Θ stay
  rw [formulaRelabelComposition]
  refine chosenOwner Decl M (arg.relabel ren) (depth.relabel ren) (added.relabel ren)
    (removed.relabel ren) (mappedRemoved.relabel ren) owner (a.relabel k) (imageAdded.relabel ren)
    (goal.relabel ren) fromAdded' fromRemoved accepted column map ?_
  intro δ h Ξ imageOwner keep' trial
  let total := h ∘ ren
  have all' (p : Formula α) (mem : p ∈ Γ) : p.relabel total ∈ Ξ := by
    simpa only [total,formulaRelabelComposition] using keep' _ (all p mem)
  have applied := finish δ total Ξ (owner.relabel h) ((a.relabel k).relabel h) imageOwner all'
    (by simpa only [total,Term.relabel_relabel] using trial)
  simpa only [total,formulaRelabelComposition] using applied

theorem exact_OpenStatMatrixTrialImages : OpenStatMatrixTrialImages := by
  intro Decl M B α Γ arg depth added removed mappedAdded mappedRemoved imageAdded goal F scan addMap removeMap member finish
  refine exact_OpenStatMatrixTrialOrigins Decl M B α Γ arg depth added removed mappedAdded mappedRemoved
    imageAdded goal scan addMap removeMap member ?_
  intro β j Δ owner a imageOwner keep trial
  refine exact_OpenStatMarkedMatrixImages Decl M B β Δ (arg.relabel j) (depth.relabel j) owner a
    imageOwner (imageAdded.relabel j) (goal.relabel j) trial.actualPair trial.removedColumn trial.addedColumn ?_
  intro γ k Θ binders _ _ _ x y stay _ _ _ leftWrap rightWrap _ _ terminal
  let total := k ∘ j
  have all (p : Formula α) (mem : p ∈ Γ) : p.relabel total ∈ Θ := by
    simpa only [total,formulaRelabelComposition] using stay _ (keep p mem)
  have selected := moveMember (mappedRemoved.relabel j) imageOwner k Θ stay trial.afterRemoved
  have result := finish γ total Θ (imageOwner.relabel k) binders x y all
    (by simpa only [total,Term.relabel_relabel] using selected) leftWrap
    (by simpa only [total,Term.relabel_relabel] using rightWrap) terminal
  simpa only [total,formulaRelabelComposition] using result

#print axioms exact_OpenStatMatrixTrialOrigins
#print axioms exact_OpenStatMatrixTrialImages

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialProofV1
