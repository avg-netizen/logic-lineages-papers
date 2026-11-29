module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1

/-! The physical Stat bag outputs can be bound in the same source body
through the original graph totality. The continuation retains the
ordered kept, removed and added values and both original permutations. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsOpenTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open SourceComputabilityFormulaSupportProof (numeral)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeOpenSyntaxProof (packedBody)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput markInput)
open Paper16AccessibilityMilestoneWrappedJoinedStatBagsTargetsV1

def OpenPhysicalStatBagsAt : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q payload r f ann label base extras g target part kept removed added : OTerm α) (goal : Formula α),
    D B Γ (eqn q (labelOutput f ann (suc label) base extras)) →
    D B Γ (eqn r (markInput g target)) →
    D B Γ (eqn payload (rawCons (numeral 4) (packedBody [part]))) →
    D B Γ (eqn part (rawCons (numeral 0) (packedBody [kept,removed,added]))) →
    D B Γ (programGraph rawStatBagsCheck (suc z) ![q,payload,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (src dst ks rs ads left right : OTerm β),
      (∀ h ∈ Γ, h.relabel j ∈ Δ) →
      PhysicalStatBagReads B Δ (base.relabel j) (target.relabel j) (kept.relabel j)
        (removed.relabel j) (added.relabel j) src dst ks rs ads left right →
      PhysicalStatBags B Δ src dst rs left right →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBagsOpenTargetsV1
