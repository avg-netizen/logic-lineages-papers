module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFramePushTargetsV1

/-! A checked frame exposes its first actual argument and old source. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameHeadTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1 (frameTerm)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (typedFrameEntry checkedFrame)

def TypedFrameEntryScalar : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty arg prior dst : OTerm α),
    G B Γ (typedFrameEntry scalar) (suc z) ![rawCons ty arg,prior,dst] →
    G B Γ scalar (suc z) ![arg]

def CheckedFrameHeadCases : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (src dst ty arg bare : OTerm α) (goal : Formula α),
    G B Γ (checkedFrame scalar) (suc z) ![frameTerm src dst (rawCons (rawCons ty arg) bare)] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (prior : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (src.relabel j) (rawCons (ty.relabel j) prior))) →
      G B Δ (checkedFrame scalar) (suc z) ![frameTerm prior (dst.relabel j) (bare.relabel j)] →
      G B Δ (typedFrameEntry scalar) (suc z)
        ![rawCons (ty.relabel j) (arg.relabel j),suc prior,dst.relabel j] →
      G B Δ scalar (suc z) ![arg.relabel j] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameHeadTargetsV1
