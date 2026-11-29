module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextLiteralFrameTargetsV1

/-! Open real constructor field guards, preserving both literal node shapes
and the original equalities at every retained field. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFrameNodesTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparseFieldCell (cellTail)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (Reports packedBody)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameFields)

def OpenConstructorFrameNodes : Prop :=
  ∀ (tag arity : Nat) (kept : List Nat) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (q w r : OTerm α) (goal : Formula α),
    D B Γ (bit (frameFields tag arity kept) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β))
      (left right : List (OTerm β)),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) → left.length = arity → right.length = arity →
      D B Δ (eqn (q.relabel j) (rawCons (numeral tag) (packedBody left))) →
      D B Δ (eqn (r.relabel j) (rawCons (numeral tag) (packedBody right))) →
      Reports B Δ (q.relabel j) cellTail left → Reports B Δ (r.relabel j) cellTail right →
      (∀ (n : Nat) (hl : n < left.length) (hr : n < right.length), n ∈ kept →
        D B Δ (eqn left[n] right[n])) →
      D B Δ (goal.relabel j)) → D B Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFrameNodesTargetsV1
