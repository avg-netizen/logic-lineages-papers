module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedPairTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextMemberFramesTargetsV1 (pairedWith)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedFocusTargetsV1 (typedFocus)

/-- A positive typed pair physically supplies the same intrinsic type
coordinate for both ordered children, without any decoder or class premise. -/
def OpenTypedPairedAnnotation : Prop :=
  ∀ (Ann : Program 1) (slot : Nat) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (q w r a b : OTerm α) (goal : Formula α),
    D B Γ (programGraph (pairedWith (typedFocus Ann) slot) (rawCons a b) ![q,w,r]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ty : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (unary Ann ty (a.relabel j)) →
      D B Δ (unary Ann ty (b.relabel j)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypedRawAnnotationsTargetsV1
