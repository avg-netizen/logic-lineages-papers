module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1

/-! Read the physical auxiliary least and its actual child-class checks. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryClassTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator childGuardedLeast)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def FilteredAuxiliaryLeastCases : Prop :=
  ∀ (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom cod fn arg target : OTerm α) (goal : Formula α),
    G B Γ (guardedLeast (headerLeast (fullAuxiliaryDecorator L))) (suc target)
      ![ctx,cod,auxiliaryTerm dom cod fn arg] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (d c f a : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (target.relabel j) (auxiliaryTerm d c f a))) →
      Nonempty (Derivation B Δ (eqn (dom.relabel j) d)) →
      Nonempty (Derivation B Δ (eqn (cod.relabel j) c)) →
      (∀ val : OTerm β, G B Δ (childGuardedLeast L) val
        ![ctx.relabel j,rawCons (dom.relabel j) (cod.relabel j),fn.relabel j] ↔
        G B Δ (childGuardedLeast L) val ![ctx.relabel j,rawCons d c,f]) →
      (∀ val : OTerm β, G B Δ (childGuardedLeast L) val
        ![ctx.relabel j,dom.relabel j,arg.relabel j] ↔
        G B Δ (childGuardedLeast L) val ![ctx.relabel j,d,a]) →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryClassTargetsV1

