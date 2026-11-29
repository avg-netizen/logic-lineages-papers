module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1

/-! Actual substitution on the original finite generated owner list. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixImagesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowAnnotationAlgorithm (declaration)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)
open Paper16AccessibilityMilestoneSharedExchangeTransparentCopyTargetsV1 (copyOwnerListTerm)

def OpenMatrixCopyOwnerList : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth f k bs es mappedBase mappedExtras : OTerm α) (domains : List Nat),
    D B Γ (matrixColumnReport false M input depth bs mappedBase) →
    D B Γ (matrixColumnReport false M input depth es mappedExtras) →
    D B Γ (matrixColumnReport false M input depth (copyOwnerListTerm f k bs es domains)
      (copyOwnerListTerm f k mappedBase mappedExtras domains))

def OpenCopyMatrixImages : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth f t k bs es left right : OTerm α) (g : OTerm α) (domains : List Nat)
    (goal : Formula α),
    D B Γ (matrixColumnReport true M input depth (labelOutput f t (suc k) bs es) left) →
    D B Γ (matrixColumnReport true M input depth (markInput g (copyOwnerListTerm f k bs es domains)) right) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mappedBase mappedExtras : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport false M (input.relabel j) (depth.relabel j) (bs.relabel j) mappedBase) →
      D B Δ (matrixColumnReport false M (input.relabel j) (depth.relabel j) (es.relabel j) mappedExtras) →
      D B Δ (eqn (left.relabel j) (labelOutput (f.relabel j) (t.relabel j)
        (suc (k.relabel j)) mappedBase mappedExtras)) →
      D B Δ (eqn (right.relabel j) (markInput (g.relabel j)
        (copyOwnerListTerm (f.relabel j) (k.relabel j) mappedBase mappedExtras domains))) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeCopyMatrixImagesTargetsV1
