module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberOpenTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedChildTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameTargets (frameValueTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFocusTargetsV1 (contextFocus)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith childFrameWith)

def FocusErase (focus : Program 3) : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (xs : Fin 3 → OTerm α) (n : OTerm α),
    D B Γ (programGraph focus (suc n) xs) →
    D B Γ (programGraph contextFocus (suc n) xs)

/-- Reading the exact guarded pair keeps the original frame, both
focused raw terms, the actual guarded pair graph, and its original
child witness read. -/
def OpenGuardedChildFrameParts : Prop :=
  ∀ (focus : Program 3), FocusErase focus →
    ∀ (slot : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r n : OTerm α) (goal : Formula α),
    D B Γ (programGraph (childFrameWith focus slot) (suc n) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a k b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (suc (n.relabel j)) (frameValueTerm a k b)) →
      D B Δ (programGraph (pairedWith focus slot) (rawCons a b)
        ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (programGraph (frameSlot 1 1) k ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (goal.relabel j)) → D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedChildTargetsV1
