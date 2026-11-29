module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypingTargetsV2

/-! Read the same cursor run at either emitted branch, retaining the corresponding original type. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypedCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumericIteration (repeatGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalCoverLexicalSlotTargets (slotCheck)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame typedFrameEntry)

def CursorTypedCases : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (index src dst entries ty : OTerm α) (goal : Formula α),
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst entries] →
    G B Γ slotCheck (suc z) ![index,src,ty] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (excess : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ
        (repeatGraph cursorStep (rawCons z excess) (index.relabel j) (rawCons (entries.relabel j) z))) →
      G B Δ slotCheck (suc z) ![excess,dst.relabel j,ty.relabel j] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (arg tail srcTail : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (repeatGraph cursorStep
        (rawCons (rawCons (rawCons (ty.relabel j) arg) tail) z)
        (index.relabel j) (rawCons (entries.relabel j) z))) →
      G B Δ (typedFrameEntry scalar) (suc z) ![rawCons (ty.relabel j) arg,suc srcTail,dst.relabel j] →
      G B Δ scalar (suc z) ![arg] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorTypedCasesTargetsV1
