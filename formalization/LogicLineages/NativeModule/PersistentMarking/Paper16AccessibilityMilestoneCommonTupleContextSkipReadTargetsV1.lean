module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusForwardTargetsV1

/-! A genuine positive skip reads the identical source head and both
actual tails, with its emitted ordered pair retained exactly. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSkipReadTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (skipOne)

def OpenContextSkipParts : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (left right result : OTerm α) (goal : Formula α),
    D B Γ (unary skipOne (suc result) (rawCons left right)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head leftTail rightTail : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (left.relabel j) (rawCons head leftTail)) →
      D B Δ (eqn (right.relabel j) (rawCons head rightTail)) →
      D B Δ (eqn (suc (result.relabel j)) (rawCons leftTail rightTail)) →
      D B Δ (goal.relabel j)) → D B Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSkipReadTargetsV1
