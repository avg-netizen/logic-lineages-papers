module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameHeadTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameEntryCellTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackParsedConsTargetsV1

/-! A checked cons contains an actual type and an actual selected argument. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparseFieldCell (cellGood)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (typedFrameEntry checkedFrame)

def GoodPackedCellCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (cell : OTerm α)
    (goal : Formula α),
    G B Γ cellGood (suc z) ![cell] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (head tail : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (cell.relabel j) (rawCons head tail))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

def CheckedFramePackedHeadCases : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst entry bare : OTerm α) (goal : Formula α),
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst (rawCons entry bare)] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (ty arg prior : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (entry.relabel j) (rawCons ty arg))) →
      Nonempty (Derivation B Δ (eqn (src.relabel j) (rawCons ty prior))) →
      G B Δ (checkedFrame scalar) (suc z) ![frameTerm prior (dst.relabel j) (bare.relabel j)] →
      G B Δ (typedFrameEntry scalar) (suc z) ![rawCons ty arg,suc prior,dst.relabel j] →
      G B Δ scalar (suc z) ![arg] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFramePackedHeadTargetsV1
