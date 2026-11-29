module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatMarkRunTargetsV1

/-! Termination of the original Stat peel when its current pair does
not match a lambda, and readout at zero fuel. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (headCode tailCode)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statMatchingLambda)
open Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1 (statPeelIterate)

def OpenStatPeelTerminalRead : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (q r start stop fuel a b : OTerm α),
    D B Γ (consGraph start q r) →
    D B Γ (programGraph statPeelIterate stop ![fuel,start]) →
    D B Γ (unary headCode a stop) → D B Γ (unary tailCode b stop) →
    D B Γ (eqn fuel z ⊔ programGraph statMatchingLambda z ![q,r]) →
    D B Γ (eqn q a) ∧ D B Γ (eqn r b)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelStopTargetsV1
