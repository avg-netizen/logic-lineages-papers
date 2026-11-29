module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameListTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalNumericIterationDefinitions

/-! A cursor remembers the still-admitted physical suffix after each pop. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalNumericIteration (repeatGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1 (cursorStep)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (checkedFrame)

def cursorSuffixRow {α : Type} (scalar : Program 1) (dst state src rest extra : OTerm α) : Formula α :=
  eqn state (rawCons rest extra) ⊓ unary (checkedFrame scalar) (suc z) (frameTerm src dst rest)

def cursorSuffixMatrix {α : Type} (scalar : Program 1) (dst state : OTerm α) : Formula (α ⊕ Fin 3) :=
  let v : Fin 3 → OTerm (α ⊕ Fin 3) := fun i => .var (.inr i)
  cursorSuffixRow scalar (dst.relabel Sum.inl) (state.relabel Sum.inl) (v 0) (v 1) (v 2)

def cursorSuffix {α : Type} (scalar : Program 1) (dst state : OTerm α) : Formula α :=
  block (cursorSuffixMatrix scalar dst state)

def CursorSuffixIntro : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dst state src rest extra : OTerm α),
    Nonempty (Derivation B Γ (eqn state (rawCons rest extra))) →
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst rest] →
    Nonempty (Derivation B Γ (cursorSuffix scalar dst state))

def CursorSuffixCases : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dst state : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (cursorSuffix scalar dst state)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (src rest extra : OTerm β),
      (∀ p ∈ Γ, p.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (state.relabel j) (rawCons rest extra))) →
      G B Δ (checkedFrame scalar) (suc z) ![frameTerm src (dst.relabel j) rest] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def CursorStepSuffix : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dst current next : OTerm α),
    Nonempty (Derivation B Γ (cursorSuffix scalar dst current)) →
    G B Γ cursorStep next ![current] →
    Nonempty (Derivation B Γ (cursorSuffix scalar dst next))

def CursorRepeatSuffix : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (dst initial count out : OTerm α),
    Nonempty (Derivation B Γ (cursorSuffix scalar dst initial)) →
    Nonempty (Derivation B Γ (repeatGraph cursorStep out count initial)) →
    Nonempty (Derivation B Γ (cursorSuffix scalar dst out))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackCursorSuffixTargetsV1
