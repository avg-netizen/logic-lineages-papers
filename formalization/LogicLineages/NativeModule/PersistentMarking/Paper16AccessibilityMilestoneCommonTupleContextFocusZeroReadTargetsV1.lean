module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusAdvanceTargetsV1

/-! At zero index the original focus exposes the two heads and their
one common raw suffix, with the exact emitted ordered pair retained. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (focusedPair contextFocus)

def OpenFocusedPairParts : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (left right result : OTerm α) (goal : Formula α),
    D B Γ (unary focusedPair (suc result) (rawCons left right)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a b tail : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (left.relabel j) (rawCons a tail)) →
      D B Δ (eqn (right.relabel j) (rawCons b tail)) →
      D B Δ (eqn (suc (result.relabel j)) (rawCons a b)) → D B Δ (goal.relabel j)) → D B Γ goal

def OpenContextFocusZeroParts : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (left right result : OTerm α) (goal : Formula α),
    D B Γ (programGraph contextFocus (suc result) ![z,left,right]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a b tail : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (left.relabel j) (rawCons a tail)) →
      D B Δ (eqn (right.relabel j) (rawCons b tail)) →
      D B Δ (eqn (suc (result.relabel j)) (rawCons a b)) → D B Δ (goal.relabel j)) → D B Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleContextFocusZeroReadTargetsV1
