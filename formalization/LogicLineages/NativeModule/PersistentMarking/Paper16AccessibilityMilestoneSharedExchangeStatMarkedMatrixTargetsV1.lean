module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatTerminalMatrixTargetsV1

/-! A real Stat trial retains the same dense binder prefix under insertion
and exposes the terminal pair in both actual matrix images. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMarkedMatrixTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkMaskTargetsV1 (statMarkPair)
open Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1 (statTerminalPair)

def OpenStatMarkedMatrixImages : Prop :=
  ∀ (Decl : Program 1) (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth q r left right : OTerm α) (goal : Formula α),
    D B Γ (Accepted (statMarkPair Decl) q r) →
    D B Γ (matrixColumnReport true M arg depth q left) →
    D B Γ (matrixColumnReport true M arg depth r right) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (binders count leafA leafB imgA imgB : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (unary poolLength count binders) →
      D B Δ (statLambdaWrapGraph (q.relabel j) binders leafA) →
      D B Δ (statLambdaWrapGraph (r.relabel j) binders leafB) →
      D B Δ (statLambdaWrapGraph (left.relabel j) binders imgA) →
      D B Δ (statLambdaWrapGraph (right.relabel j) binders imgB) →
      D B Δ (matrixColumnReport true M (arg.relabel j) (add (depth.relabel j) count) leafA imgA) →
      D B Δ (matrixColumnReport true M (arg.relabel j) (add (depth.relabel j) count) leafB imgB) →
      D B Δ (statTerminalPair Decl imgA imgB) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMarkedMatrixTargetsV1
