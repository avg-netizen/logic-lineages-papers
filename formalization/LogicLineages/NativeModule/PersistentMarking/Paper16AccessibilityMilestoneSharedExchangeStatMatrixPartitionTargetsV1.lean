module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV2

/-! The actual term-matrix entry map carries the two original Stat
partition permutations and preserves the positive removal list. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalScratchAppendOpenTargets (appendGraph)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1 (PhysicalStatBags)
open Paper16AccessibilityMilestoneWrappedJoinedStatMappedBagsTargetsV2 (StatMappedPermutations)

def OpenScratchMapPositiveRemoval : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth removed image : OTerm α),
    D B Γ (ltF z removed) →
    D B Γ (programGraph (scratchMap F) image ![removed,arg,depth]) →
    D B Γ (ltF z image)

def StatPartitionMapReports (F : Program 3) (B : Positive (Fin 1)) {α : Type}
    (Γ : List (Formula α)) (arg depth : OTerm α) (source image : Fin 7 → OTerm α) : Prop :=
  ∀ slot, D B Γ (programGraph (scratchMap F) (image slot) ![source slot,arg,depth])

def OpenStatPartitionMapGeometry : Prop :=
  ∀ (F : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth src dst kept removed added joinedSource joinedTarget : OTerm α) (image : Fin 7 → OTerm α),
    PhysicalStatBags B Γ src dst removed joinedSource joinedTarget →
    D B Γ (appendGraph joinedSource kept removed) → D B Γ (appendGraph joinedTarget kept added) →
    StatPartitionMapReports F B Γ arg depth ![src,dst,kept,removed,added,joinedSource,joinedTarget] image →
    StatMappedPermutations B Γ (image 0) (image 1) (image 2) (image 3) (image 4) (image 5) (image 6) ∧
      D B Γ (ltF z (image 3))

def OpenStatMatrixPartitionImages : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth beforeBase beforeTarget afterBase afterTarget src dst kept removed added joinedSource joinedTarget : OTerm α)
    (goal : Formula α),
    let F := matrixScratchEntry M
    D B Γ (parserGraph (suc src) beforeBase) → D B Γ (parserGraph (suc dst) beforeTarget) →
    D B Γ (matrixColumnReport false M arg depth beforeBase afterBase) →
    D B Γ (matrixColumnReport false M arg depth beforeTarget afterTarget) →
    PhysicalStatBags B Γ src dst removed joinedSource joinedTarget →
    D B Γ (appendGraph joinedSource kept removed) → D B Γ (appendGraph joinedTarget kept added) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (image : Fin 7 → OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc (image 0)) (afterBase.relabel j)) →
      D B Δ (parserGraph (suc (image 1)) (afterTarget.relabel j)) →
      StatPartitionMapReports F B Δ (arg.relabel j) (depth.relabel j)
        ![src.relabel j,dst.relabel j,kept.relabel j,removed.relabel j,added.relabel j,
          joinedSource.relabel j,joinedTarget.relabel j] image →
      StatMappedPermutations B Δ (image 0) (image 1) (image 2) (image 3) (image 4) (image 5) (image 6) →
      D B Δ (ltF z (image 3)) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixPartitionTargetsV1
