module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryClassTargetsV1

/-! Recover each operand's actual shared packed least from the accepted application. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryOperandsTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralAtomicLeastGuardProof (guardedLeast)
open NumberedWindowInternalLiteralFullAuxiliaryDecoratorProof (fullAuxiliaryDecorator)
open NumberedWindowInternalLiteralHeaderLeastGuardProof (headerLeast)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open NumberedWindowInternalSparseRawFunctionFrameTargets (auxiliaryTerm)
open Paper16AccessibilityMilestoneStructuralStackBoundSeedTargetsV1 (G)

def FilteredAuxiliaryOperands : Prop :=
  ∀ (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx dom cod fn arg atResult : OTerm α) (goal : Formula α),
    let actual := guardedLeast (headerLeast (fullAuxiliaryDecorator L))
    G B Γ actual (suc fn) ![ctx,rawCons dom cod,fn] →
    G B Γ actual (suc arg) ![ctx,dom,arg] →
    G B Γ actual (suc atResult) ![ctx,cod,auxiliaryTerm dom cod fn arg] →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (f a : OTerm β),
      (∀ φ ∈ Γ, φ.relabel j ∈ Δ) →
      Nonempty (Derivation B Δ (eqn (atResult.relabel j)
        (auxiliaryTerm (dom.relabel j) (cod.relabel j) f a))) →
      G B Δ L (suc (fn.relabel j)) ![ctx.relabel j,rawCons (dom.relabel j) (cod.relabel j),fn.relabel j] →
      G B Δ L (suc (fn.relabel j)) ![ctx.relabel j,rawCons (dom.relabel j) (cod.relabel j),f] →
      G B Δ L (suc (arg.relabel j)) ![ctx.relabel j,dom.relabel j,arg.relabel j] →
      G B Δ L (suc (arg.relabel j)) ![ctx.relabel j,dom.relabel j,a] →
      Nonempty (Derivation B Δ (goal.relabel j))) →
    Nonempty (Derivation B Γ goal)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAuxiliaryOperandsTargetsV1
