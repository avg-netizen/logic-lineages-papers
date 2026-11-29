module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextSkipReadTargetsV1

/-! Read the genuine first physical skip of a successful focus and
recover the same lower-index focus at its actual two tails. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (skipOne contextFocus)

def OpenContextFocusAfterDeadSkip : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (position left right : OTerm α),
    D B Γ (unary skipOne z (rawCons left right)) →
    D B Γ (programGraph contextFocus z ![suc position,left,right])

def OpenContextFocusAfterSkip : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (position left right leftTail rightTail out : OTerm α),
    D B Γ (unary skipOne (rawCons leftTail rightTail) (rawCons left right)) →
    D B Γ (programGraph contextFocus out ![suc position,left,right]) →
    D B Γ (programGraph contextFocus out ![position,leftTail,rightTail])

def OpenContextFocusSuccessorParts : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (position left right out : OTerm α) (goal : Formula α),
    D B Γ (programGraph contextFocus (suc out) ![suc position,left,right]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head leftTail rightTail : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (left.relabel j) (rawCons head leftTail)) →
      D B Δ (eqn (right.relabel j) (rawCons head rightTail)) →
      D B Δ (programGraph contextFocus (suc (out.relabel j)) ![position.relabel j,leftTail,rightTail]) →
      D B Δ (goal.relabel j)) → D B Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceTargetsV1
