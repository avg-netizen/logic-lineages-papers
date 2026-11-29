module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberChildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameTargets (frameValueTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusMembersTargetsV1 (focusChecked)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith childFrameWith)

/-- The positive checked frame exposes the same original child pair, its
physical occurrence-guarded focus and its original child witness read. -/
def OpenCheckedChildFrameParts : Prop :=
  ∀ (slot : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r n : OTerm α) (goal : Formula α),
    D B Γ (programGraph (childFrameWith focusChecked slot) (suc n) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a k b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (suc (n.relabel j)) (frameValueTerm a k b)) →
      D B Δ (programGraph (pairedWith focusChecked slot) (rawCons a b)
        ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (programGraph (frameSlot 1 1) k ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberChildTargetsV1
