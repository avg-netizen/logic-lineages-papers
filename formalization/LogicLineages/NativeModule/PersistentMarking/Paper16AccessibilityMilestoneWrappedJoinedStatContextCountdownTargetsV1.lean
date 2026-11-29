module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2

/-! A countdown after enclosing the physical numbered term in a common
context. The stamp observer supplies actual contextual least reports.
The step clause supplies only the single predecessor edge in the
original fixed path program. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatContextCountdownTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalMatchReductionTargets (suppliedEdge)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2 (stampLeast StampLeastInScope)

def ContextLowerInScope (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (observer path : Program 3) (ctx ty head stored bs es : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (stamp src dst : OTerm β),
    (∀ h ∈ Γ, h.relabel j ∈ Δ) →
    D B Δ (stampLeast observer (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
      (bs.relabel j) (es.relabel j) (suc stamp) src) →
    D B Δ (stampLeast observer (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
      (bs.relabel j) (es.relabel j) stamp dst) →
    D B Δ (suppliedEdge path
      (addressTerm (ctx.relabel j) (ty.relabel j) src)
      (addressTerm (ctx.relabel j) (ty.relabel j) dst))

def OpenStatContextCountdown : Prop :=
  ∀ (i cv tv : Program 1) (middle : Program 5) (L observer : Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (ctx ty head stored bs es low high a b : OTerm α),
    let path := statChildPath i cv tv middle L
    StampLeastInScope B Γ observer ctx ty head stored bs es →
    ContextLowerInScope B Γ observer path ctx ty head stored bs es →
    D B Γ (ltF low high) →
    D B Γ (stampLeast observer ctx ty head stored bs es high a) →
    D B Γ (stampLeast observer ctx ty head stored bs es low b) →
    D B Γ (suppliedEdge path (addressTerm ctx ty a) (addressTerm ctx ty b))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatContextCountdownTargetsV1
