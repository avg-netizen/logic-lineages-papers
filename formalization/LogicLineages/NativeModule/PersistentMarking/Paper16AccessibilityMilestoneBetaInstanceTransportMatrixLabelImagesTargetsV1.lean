module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (suc z)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)

def OpenMatrixMarkImages : Prop :=
  ∀ (G : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth head ty k base left right : OTerm α) (goal : Formula α),
    D B Γ (matrixColumnReport true G input depth (markInput head base) left) →
    D B Γ (matrixColumnReport true G input depth (labelOutput head ty k base z) right) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (baseImage : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport false G (input.relabel j) (depth.relabel j) (base.relabel j) baseImage) →
      D B Δ (eqn (left.relabel j) (markInput (head.relabel j) baseImage)) →
      D B Δ (eqn (right.relabel j) (labelOutput (head.relabel j) (ty.relabel j) (k.relabel j) baseImage z)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenMatrixLowerImages : Prop :=
  ∀ (G : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth head ty k base extras left right : OTerm α) (goal : Formula α),
    D B Γ (matrixColumnReport true G input depth (labelOutput head ty (suc k) base extras) left) →
    D B Γ (matrixColumnReport true G input depth (labelOutput head ty k base extras) right) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (baseImage extraImage : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport false G (input.relabel j) (depth.relabel j) (base.relabel j) baseImage) →
      D B Δ (matrixColumnReport false G (input.relabel j) (depth.relabel j) (extras.relabel j) extraImage) →
      D B Δ (eqn (left.relabel j) (labelOutput (head.relabel j) (ty.relabel j)
        (suc (k.relabel j)) baseImage extraImage)) →
      D B Δ (eqn (right.relabel j) (labelOutput (head.relabel j) (ty.relabel j)
        (k.relabel j) baseImage extraImage)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesTargetsV1
