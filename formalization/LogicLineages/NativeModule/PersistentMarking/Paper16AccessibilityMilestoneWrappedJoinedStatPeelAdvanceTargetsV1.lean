module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

/-! One actual positive peel transition keeps the exact remaining
iterator run, with both physical lambda bodies in its original pair. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelAdvanceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statMatchingLambda)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (statPeelIterate statPeelStateStep)

def OpenStatPeelMatchedAdvance : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q r state fuel out : OTerm α) (goal : Formula α),
    D B Γ (consGraph state q r) →
    D B Γ (Accepted statMatchingLambda q r) →
    D B Γ (programGraph statPeelIterate out ![suc fuel,state]) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (binder a b next : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (rawLambdaTerm binder a)) →
      D B Δ (eqn (r.relabel j) (rawLambdaTerm binder b)) →
      D B Δ (consGraph next a b) →
      D B Δ (programGraph statPeelStateStep next ![state.relabel j]) →
      D B Δ (programGraph statPeelIterate (out.relabel j) ![fuel.relabel j,next]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelAdvanceTargetsV1
