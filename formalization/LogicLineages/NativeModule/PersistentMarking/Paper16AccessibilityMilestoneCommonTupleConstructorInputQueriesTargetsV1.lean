module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleMatrixQueryFamilyTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorInputQueriesTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseFieldParserTargets (parserGraph)
open Paper16AccessibilityMilestoneBetaInstanceTransportMatrixCancellationChildTargetsV1 (matrixColumnReport)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextArgsParserTargetsV1 (parserPresent)
def OpenConstructorInputQueries : Prop :=
  ∀ (M : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (input depth a b left right : OTerm α) (goal : Formula α),
    D B Γ (parserPresent left) → D B Γ (parserPresent right) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ls rs : OTerm β) (out : Fin 4 → OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      D B Δ (parserGraph (suc ls) (left.relabel j)) →
      D B Δ (parserGraph (suc rs) (right.relabel j)) →
      (∀ i : Fin 4, D B Δ (matrixColumnReport ((![true,true,false,false] : Fin 4 → Bool) i) M
        (input.relabel j) (depth.relabel j) (((![a,b,left,right] : Fin 4 → OTerm α) i).relabel j) (out i))) →
      D B Δ (goal.relabel j)) → D B Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorInputQueriesTargetsV1
