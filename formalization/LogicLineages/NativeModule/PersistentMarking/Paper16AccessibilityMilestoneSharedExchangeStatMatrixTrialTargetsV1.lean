module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeScratchMapPreimageTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMarkedMatrixTargetsV1

/-! A mapped added occurrence follows its actual original removal scan
to a real mapped removed owner and its positive Stat terminal pair. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseScratchMembershipTargets (memberGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixScratchParserTargetsV2 (matrixScratchEntry)
open Paper16AccessibilityMilestoneBetaInstanceTransportScratchMapTargetsV1 (scratchMap)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatRemovedScanTargetsV1 (allStatRemoved)

structure StatMatrixTrial (Decl : Program 1) (M : Program 3) (B : Positive (Fin 1))
    {α : Type} (Γ : List (Formula α))
    (arg depth added removed mappedRemoved owner a imageOwner imageAdded : OTerm α) : Prop where
  beforeAdded : D B Γ (memberGraph added a)
  beforeRemoved : D B Γ (memberGraph removed owner)
  afterRemoved : D B Γ (memberGraph mappedRemoved imageOwner)
  actualPair : D B Γ (Accepted (statMarkPair Decl) owner a)
  removedColumn : D B Γ (matrixColumnReport true M arg depth owner imageOwner)
  addedColumn : D B Γ (matrixColumnReport true M arg depth a imageAdded)

def OpenStatMatrixTrialOrigins : Prop :=
  ∀ (Decl : Program 1) (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth added removed mappedAdded mappedRemoved imageAdded : OTerm α) (goal : Formula α),
    let F := matrixScratchEntry M
    D B Γ (programGraph (allStatRemoved (statMarkPair Decl)) (suc z) ![added,removed]) →
    D B Γ (programGraph (scratchMap F) mappedAdded ![added,arg,depth]) →
    D B Γ (programGraph (scratchMap F) mappedRemoved ![removed,arg,depth]) →
    D B Γ (memberGraph mappedAdded imageAdded) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (owner a imageOwner : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      StatMatrixTrial Decl M B Δ (arg.relabel j) (depth.relabel j)
        (added.relabel j) (removed.relabel j) (mappedRemoved.relabel j) owner a imageOwner (imageAdded.relabel j) →
      D B Δ (goal.relabel j)) → D B Γ goal

def OpenStatMatrixTrialImages : Prop :=
  ∀ (Decl : Program 1) (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth added removed mappedAdded mappedRemoved imageAdded : OTerm α) (goal : Formula α),
    let F := matrixScratchEntry M
    D B Γ (programGraph (allStatRemoved (statMarkPair Decl)) (suc z) ![added,removed]) →
    D B Γ (programGraph (scratchMap F) mappedAdded ![added,arg,depth]) →
    D B Γ (programGraph (scratchMap F) mappedRemoved ![removed,arg,depth]) →
    D B Γ (memberGraph mappedAdded imageAdded) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (owner binders leafA leafB : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (memberGraph (mappedRemoved.relabel j) owner) →
      D B Δ (statLambdaWrapGraph owner binders leafA) →
      D B Δ (statLambdaWrapGraph (imageAdded.relabel j) binders leafB) →
      D B Δ (statTerminalPair Decl leafA leafB) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixTrialTargetsV1
