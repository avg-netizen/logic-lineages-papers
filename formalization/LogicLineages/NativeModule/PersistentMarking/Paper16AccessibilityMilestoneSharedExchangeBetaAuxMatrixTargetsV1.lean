module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixProjectedApplicationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaMatrixReplayTargetsV1

/-! The actual matrix image of the original raw beta source uses
the original literal lambda's next-depth body and ordinary argument. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaAuxMatrixTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalCoverLambdaLayerTargets (lambdaTerm)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)

def OpenBetaAuxMatrixCoordinates : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (outside depth dom cod body inner left : OTerm α) (goal : Formula α),
    D B Γ (matrixColumnReport true M outside depth (auxiliaryTerm dom cod (lambdaTerm dom body) inner) left) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (newBody newInner : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport true M (outside.relabel j) (suc (depth.relabel j)) (body.relabel j) newBody) →
      D B Δ (matrixColumnReport true M (outside.relabel j) (depth.relabel j) (inner.relabel j) newInner) →
      D B Δ (eqn (left.relabel j)
        (auxiliaryTerm (dom.relabel j) (cod.relabel j) (lambdaTerm (dom.relabel j) newBody) newInner)) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeBetaAuxMatrixTargetsV1
