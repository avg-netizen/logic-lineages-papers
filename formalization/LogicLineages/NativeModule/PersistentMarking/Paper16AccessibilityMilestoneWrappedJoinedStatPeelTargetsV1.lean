module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafOpenProof
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecDefinitions
public import LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalizationDefinitions

/-! The Stat peel program keeps the original raw pair and only advances
through two physically matched lambda binders. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodec (consCode headCode tailCode)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open LogicLineages.ComputabilityKnowledge.GorbowVerifierNormalization (normalize)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowStatAlgorithm (peelStep)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (Accepted atEndpoint)
open Paper16AccessibilityMilestoneWrappedJoinedStatAtomTargetsV2 (statMatchingLambda)

def onStatPair (p : Program 2) : Program 1 := .composition p ![headCode,tailCode]

def statPeeledChildren : Program 2 :=
  .composition consCode ![atEndpoint (field 1) 0,atEndpoint (field 1) 1]

def statPeelStateStep : Program 1 :=
  branch (normalize (onStatPair statMatchingLambda)) (.projection 0) (onStatPair statPeeledChildren)

def statPeelIterate : Program 2 :=
  .recursion (.projection 0) (.composition statPeelStateStep ![.projection 1])

def statPeelPair : Program 2 :=
  .composition statPeelIterate ![.projection 0,consCode]

def OpenStatMatchingLambda : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)) (q r : OTerm α) (goal : Formula α),
    D B Γ (Accepted statMatchingLambda q r) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (binder a b : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (q.relabel j) (rawLambdaTerm binder a)) →
      D B Δ (eqn (r.relabel j) (rawLambdaTerm binder b)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def StatPeelStepNumeric : Prop :=
  ∀ q r : Nat, evaluate statPeelStateStep ((1 + Nat.pair q r) ::ᵥ nil) =
    1 + Nat.pair (peelStep (q,r)).1 (peelStep (q,r)).2

def StatPeelPairNumeric : Prop :=
  ∀ q r : Nat, evaluate statPeelPair (q ::ᵥ r ::ᵥ nil) =
    1 + Nat.pair (NumberedWindowStatAlgorithm.peel q (q,r)).1
      (NumberedWindowStatAlgorithm.peel q (q,r)).2

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatPeelTargetsV1
