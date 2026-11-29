module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneBetaInstanceTransportMatrixLabelImagesTargetsV1

/-! The actual numbered-to-ordinary Stat endpoints retain their written
headers and labels, with three genuine mapped raw argument columns. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatParentMatrixTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (markInput labelOutput)

def OpenStatParentMatrixImages : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (arg depth q r left right f stored stamp base extras g args : OTerm α) (goal : Formula α),
    D B Γ (eqn q (labelOutput f stored (suc stamp) base extras)) →
    D B Γ (eqn r (markInput g args)) →
    D B Γ (matrixColumnReport true M arg depth q left) →
    D B Γ (matrixColumnReport true M arg depth r right) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (mappedBase mappedExtras mappedArgs : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (matrixColumnReport false M (arg.relabel j) (depth.relabel j) (base.relabel j) mappedBase) →
      D B Δ (matrixColumnReport false M (arg.relabel j) (depth.relabel j) (extras.relabel j) mappedExtras) →
      D B Δ (matrixColumnReport false M (arg.relabel j) (depth.relabel j) (args.relabel j) mappedArgs) →
      D B Δ (eqn (left.relabel j) (labelOutput (f.relabel j) (stored.relabel j) (suc (stamp.relabel j))
        mappedBase mappedExtras)) →
      D B Δ (eqn (right.relabel j) (markInput (g.relabel j) mappedArgs)) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSharedExchangeStatParentMatrixTargetsV1
