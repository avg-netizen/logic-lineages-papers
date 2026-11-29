module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionTargetsV1

def MatrixFusionChild : Prop :=
  ∀ (term : Bool) (F G J : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw child env arg pushed depth : OTerm α) (goal : Formula α),
    D B Γ (ltF child raw) →
    D B Γ (fusionBelowRaw F G J raw) →
    D B Γ (fusionBoundPolicy F G J env arg pushed) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (intermediate result : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport term F (env.relabel j) (suc (depth.relabel j))
        (child.relabel j) intermediate) →
      D B Δ (matrixColumnReport term J (pushed.relabel j) (depth.relabel j)
        (child.relabel j) result) →
      D B Δ (matrixColumnReport term G (arg.relabel j) (depth.relabel j) intermediate result) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def MatrixFusionParent : Prop :=
  ∀ (term : Bool) (F G J : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (raw env arg pushed depth madeIntermediate madeResult intermediate result : OTerm α),
    D B Γ (matrixColumnReport term F env (suc depth) raw madeIntermediate) →
    D B Γ (matrixColumnReport term J pushed depth raw madeResult) →
    D B Γ (matrixColumnReport term G arg depth madeIntermediate madeResult) →
    D B Γ (matrixColumnReport term F env (suc depth) raw intermediate) →
    D B Γ (matrixColumnReport term J pushed depth raw result) →
    D B Γ (matrixColumnReport term G arg depth intermediate result)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixFusionChildTargetsV1
