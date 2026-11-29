module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2
import LogicLineages.PersistentMarking.NumberedWindowInternalOriginEmptyRemovedProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseFieldParserOpenSyntaxProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparseMinimumBoundWitnessProof
import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAcceptanceSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDecompositionSupportProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalQuotientComparisonProof
import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalSquareRootArithmeticSupportProof

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionGeometryProofV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptanceSupportProof (programCases)
open ID1Completion.InternalBetaTotalityProof (addHyp)
open ID1Completion.InternalControlGraphSupportProof (programRename)
open ID1Completion.InternalEqualityTest (predecessor)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalGraphCompositionFunctionalityProof (renameInto)
open ID1Completion.InternalListCodecDecompositionSupportProof (predecessorAtNonzero nonzeroRename)
open ID1Completion.InternalListCodecSupportProof (consGraph consDestruction)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF orderRename)
open ID1Completion.InternalQuotientComparisonProof (zeroLessSuccessor)
open ID1Completion.InternalSquareRootArithmeticSupportProof (orderRight)
open ID1Completion.InternalTagArithmeticSupportProof (symm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn eqnRelabel suc z zRelabel)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalOriginEmptyRemovedProof (exact_OpenScratchNonzeroCases)
open NumberedWindowInternalSparseFieldParserOpenSyntaxProof (tripleInputsRename)
open NumberedWindowInternalSparseMinimumBoundWitnessProof (irrefl)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (inputsRename)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapCasesProofV1 (exact_ScratchMapConsCases)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMappedPermutationProofV1 (exact_ScratchMappedPermutation)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsMapAppendProofV1 (exact_OpenScratchMapAppend)
open Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionTargetsV1
open Paper16AccessibilityMilestoneSubstitutionInductionSyntaxV2 (andI)

attribute [local irreducible] programGraph
variable {B : Positive (Fin 1)} {α : Type} {Γ : List (Formula α)}

private theorem removedNonzero (removed : OTerm α) (positive : D B Γ (ltF z removed)) :
    D B Γ (eqn removed z).not := by
  obtain ⟨p⟩ := positive
  let eq := eqn removed z
  have considered : Derivation B (eq :: Γ) eq := .hypothesis List.mem_cons_self
  have bad := orderRight z considered (addHyp p eq)
  obtain ⟨no⟩ := irrefl (body:=B) (Γ:=Γ) (z : OTerm α)
  exact ⟨.implicationIntroduction (.implicationElimination (addHyp no eq) bad)⟩

private theorem positiveCons (raw head tail : OTerm α) (cell : D B Γ (consGraph raw head tail)) :
    D B Γ (ltF z raw) := by
  have nonzero : D B Γ (eqn raw z).not :=
    (consDestruction raw head tail cell).map
      (fun d => Derivation.conjunctionRight (Derivation.conjunctionRight d))
  apply programCases predecessor ![raw] (ltF z raw)
  intro β j Δ previous keep inspected
  have nz : D B Δ (eqn (raw.relabel j) z).not := by
    simpa only [nonzeroRename] using renameInto nonzero j Δ keep
  have pred : D B Δ (programGraph predecessor previous ![raw.relabel j]) := by
    simpa only [inputsRename] using inspected
  obtain ⟨e⟩ := predecessorAtNonzero (raw.relabel j) previous nz pred
  simp only [orderRename,zRelabel]
  exact ⟨orderRight z (symm e) (zeroLessSuccessor previous)⟩

theorem exact_OpenScratchMapPositiveRemoval : OpenScratchMapPositiveRemoval := by
  intro F B α Γ arg depth removed image positive mapped
  let goal := ltF z image
  refine exact_OpenScratchNonzeroCases B α Γ removed goal (removedNonzero removed positive) ?_
  intro β j Δ head tail keep cons
  have m : D B Δ (programGraph (scratchMap F) (image.relabel j)
      ![removed.relabel j,arg.relabel j,depth.relabel j]) := by
    simpa only [programRename,tripleInputsRename] using renameInto mapped j Δ keep
  refine exact_ScratchMapConsCases F B β Δ (removed.relabel j) (arg.relabel j) (depth.relabel j)
    head tail (image.relabel j) (goal.relabel j) cons m ?_
  intro γ k Θ mappedHead mappedTail _ _ _ output
  simpa only [goal,orderRename,zRelabel] using positiveCons ((image.relabel j).relabel k) mappedHead mappedTail output

theorem exact_OpenStatPartitionMapGeometry : OpenStatPartitionMapGeometry := by
  intro F B α Γ arg depth src dst kept removed added joinedSource joinedTarget image bags left right graphs
  have leftPerm := exact_ScratchMappedPermutation F B α Γ src joinedSource arg depth (image 0) (image 5)
    (andI bags.sourcePermutation (andI (graphs 0) (graphs 5)))
  have rightPerm := exact_ScratchMappedPermutation F B α Γ dst joinedTarget arg depth (image 1) (image 6)
    (andI bags.targetPermutation (andI (graphs 1) (graphs 6)))
  have leftAppend := exact_OpenScratchMapAppend F B α Γ kept removed arg depth (image 3) joinedSource (image 2)
    (image 5) (graphs 3) left (graphs 2) (graphs 5)
  have rightAppend := exact_OpenScratchMapAppend F B α Γ kept added arg depth (image 4) joinedTarget (image 2)
    (image 6) (graphs 4) right (graphs 2) (graphs 6)
  exact ⟨⟨leftPerm,rightPerm,leftAppend,rightAppend⟩,
    exact_OpenScratchMapPositiveRemoval F B α Γ arg depth removed (image 3) bags.nonemptyRemoval (graphs 3)⟩

#print axioms exact_OpenScratchMapPositiveRemoval
#print axioms exact_OpenStatPartitionMapGeometry

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionGeometryProofV1
