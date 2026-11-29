module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralRootDispatchOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawFunctionFrameTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawFunctionFrameTargets (frameValueTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextFrameTargetsV1

/-- The actual positive child frame gives the focused raw pair, original
witness selector and exact emitted ordered frame in the same context. -/
def ContextChildFrameParts : Prop :=
  ∀ (slot : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r n : OTerm α) (goal : Formula α),
    D B Γ (programGraph (childFrame slot) (suc n) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (a k b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (suc (n.relabel j)) (frameValueTerm a k b)) →
      D B Δ (programGraph (pairedChildren slot) (rawCons a b) ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (programGraph (frameSlot 1 1) k ![q.relabel j,w.relabel j,r.relabel j]) →
      D B Δ (goal.relabel j)) → D B Γ goal

def ContextChildFrameIntro : Prop :=
  ∀ (slot : Nat) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q w r a k b : OTerm α),
    D B Γ (programGraph (pairedChildren slot) (rawCons a b) ![q,w,r]) →
    D B Γ (programGraph (frameSlot 1 1) k ![q,w,r]) →
    D B Γ (programGraph (childFrame slot) (frameValueTerm a k b) ![q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextPairOpenTargetsV1
