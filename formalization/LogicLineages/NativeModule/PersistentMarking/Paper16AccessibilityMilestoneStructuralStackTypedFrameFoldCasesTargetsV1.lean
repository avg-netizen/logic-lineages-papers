module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameStepTargetsV1

/-! Exact structural elimination on an admitted native list cons. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)
open Paper16AccessibilityMilestoneStructuralStackTypedFrameTargetsV2 (typedFrameFold typedFrameEntry)

def TypedFrameFoldConsCases : Prop :=
  ∀ (scalar : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ty arg code tail src dst : OTerm α) (goal : Formula α),
    Nonempty (Derivation B Γ (consGraph code (rawCons ty arg) tail)) →
    G B Γ (typedFrameFold scalar) (suc src) ![code,dst] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (prior : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      G B Δ (typedFrameFold scalar) (suc prior) ![tail.relabel j,dst.relabel j] →
      G B Δ (typedFrameEntry scalar) (suc z) ![rawCons (ty.relabel j) (arg.relabel j),suc prior,dst.relabel j] →
      Nonempty (Derivation B Δ (eqn (src.relabel j) (rawCons (ty.relabel j) prior))) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackTypedFrameFoldCasesTargetsV1

