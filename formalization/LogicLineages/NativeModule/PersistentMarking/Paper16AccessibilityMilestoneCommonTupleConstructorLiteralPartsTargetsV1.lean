module
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorFrameNodesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1

/-! Literalize each original guarded constructor frame, retaining its true
focused pair and all common original metadata. -/
@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorLiteralPartsTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneCommonTupleConstructorSlotTargetsV1 (slotParent)
open Paper16AccessibilityMilestoneCommonTupleTypedConstructorWrappedForwardTargetsV1 (slotWitnessTag)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextDispatchTargetsV1 (ConstructorFrameKind)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1 (frameFields)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)

def OpenTypedConstructorLiteralParts : Prop :=
  ∀ (Ann : Program 1) (tag head arity slot : Nat) (kept : List Nat),
    ConstructorFrameKind tag head arity slot kept →
    ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q w r a b : OTerm α)
      (goal : Formula α),
      D B Γ (bit (frameFields head arity kept) ![q,w,r]) →
      D B Γ (programGraph (pairedWith (typedFocus Ann) slot) (rawCons a b) ![q,w,r]) →
      (∀ (numbered extras : Bool) (β : Type) (j : α → β) (Δ : List (Formula β))
        (h written stamp fixedField position left right : OTerm β),
        tag = slotWitnessTag numbered extras → (∀ p ∈ Γ, p.relabel j ∈ Δ) →
        D B Δ (eqn (q.relabel j) (slotParent numbered extras h written stamp fixedField left)) →
        D B Δ (eqn (r.relabel j) (slotParent numbered extras h written stamp fixedField right)) →
        D B Δ (programGraph (typedFocus Ann) (rawCons (a.relabel j) (b.relabel j)) ![position,left,right]) →
        D B Δ (goal.relabel j)) → D B Γ goal
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleConstructorLiteralPartsTargetsV1
