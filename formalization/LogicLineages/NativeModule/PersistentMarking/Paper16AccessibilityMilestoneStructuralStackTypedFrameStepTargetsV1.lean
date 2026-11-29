module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2

/-! Open reconstruction of the source prefix at each admitted frame entry. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameStepTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (typedFrameStep typedFrameEntry)

def TypedFrameStepAtSource : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty arg prior dst src : OTerm α),
    G B Γ (typedFrameStep scalar) (suc src) ![rawCons ty arg,suc prior,dst] ↔
      G B Γ (typedFrameEntry scalar) (suc z) ![rawCons ty arg,suc prior,dst] ∧
      Nonempty (Derivation B Γ (eqn src (rawCons ty prior)))

def TypedFrameStepPreviousCases : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty arg previous dst src : OTerm α) (goal : Formula α),
    G B Γ (typedFrameStep scalar) (suc src) ![rawCons ty arg,previous,dst] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (prior : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (previous.relabel j) (suc prior))) →
      G B Δ (typedFrameEntry scalar) (suc z) ![rawCons (ty.relabel j) (arg.relabel j),suc prior,dst.relabel j] →
      Nonempty (Derivation B Δ (eqn (src.relabel j) (rawCons (ty.relabel j) prior))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameStepTargetsV1

