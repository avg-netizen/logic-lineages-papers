module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatPoolLengthTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalClosedProgramsDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! The same physical dense binder list is retained across the actual
positive singleton-matrix argument insertion. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalClosedPrograms (allBlock)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalAdditionLawsProof (add)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseDirectedRounds (poolLength)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

def statWrapMatrixFacts {α : Type} (M : Program 3) (binders arg depth raw leaf image mapped count : OTerm α) : Formula α :=
  statLambdaWrapGraph raw binders leaf ⊓
    (statLambdaWrapGraph image binders mapped ⊓
      (unary poolLength count binders ⊓ matrixColumnReport true M arg (add depth count) leaf mapped))

def statWrapMatrixClause {α : Type} (M : Program 3) (binders arg depth raw leaf image mapped count : OTerm α) : Formula α :=
  (statWrapMatrixFacts M binders arg depth raw leaf image mapped count).imp
    (matrixColumnReport true M arg depth raw image)

def statWrapMatrixBody {α : Type} (M : Program 3) (binders : OTerm α) : Formula (α ⊕ Fin 7) :=
  let v : Fin 7 → OTerm (α ⊕ Fin 7) := fun i => .var (.inr i)
  statWrapMatrixClause M (binders.relabel Sum.inl) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)

def statWrapMatrixRow {α : Type} (M : Program 3) (binders : OTerm α) : Formula α :=
  allBlock (statWrapMatrixBody M binders)

def OpenStatWrapMatrixForward : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders arg depth raw leaf image mapped count : OTerm α),
    D B Γ (statWrapMatrixFacts M binders arg depth raw leaf image mapped count) →
    D B Γ (matrixColumnReport true M arg depth raw image)

def OpenStatWrapMatrixImage : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders arg depth raw leaf image count : OTerm α) (goal : Formula α),
    D B Γ (statLambdaWrapGraph raw binders leaf) →
    D B Γ (unary poolLength count binders) →
    D B Γ (matrixColumnReport true M arg depth raw image) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mapped : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (statLambdaWrapGraph (image.relabel j) (binders.relabel j) mapped) →
      D B Δ (matrixColumnReport true M (arg.relabel j) (add (depth.relabel j) (count.relabel j)) (leaf.relabel j) mapped) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatMatrixWrapTargetsV2
