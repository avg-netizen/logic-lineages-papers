module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelAdvanceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopTargetsV1

/-! An original physical peel run either has the two original terminal
nodes already in the current cell or has a real matched lambda step
and the exact smaller-fuel suffix. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelCasesTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (headCode tailCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (statPeelIterate)

def OpenStatPeelCases : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q r start stop fuel a b : OTerm α) (goal : Formula α),
    D B Γ (consGraph start q r) →
    D B Γ (programGraph statPeelIterate stop ![fuel,start]) →
    D B Γ (unary headCode a stop) → D B Γ (unary tailCode b stop) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (a.relabel j)) →
      D B Δ (eqn (r.relabel j) (b.relabel j)) →
      D B Δ (goal.relabel j)) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (n d u v next : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (fuel.relabel j) (suc n)) →
      D B Δ (eqn (q.relabel j) (rawLambdaTerm d u)) →
      D B Δ (eqn (r.relabel j) (rawLambdaTerm d v)) →
      D B Δ (consGraph next u v) →
      D B Δ (programGraph statPeelIterate (stop.relabel j) ![n,next]) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelCasesTargetsV1
