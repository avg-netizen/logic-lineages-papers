module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardTargetsV1

/-! The literal lambda witness is nested once for each actual binder
in the same physical prefix as the source and target raw terms. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursion (listRec recGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparseRawRun (ownRun)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

def statWitnessWrapStep : Program 3 :=
  consOf (literal 3 1) (consOf (.projection 1) (constantZero 3))

def statWitnessWrap : Program 2 :=
  listRec (.projection 0) statWitnessWrapStep

def statWitnessWrapGraph {α : Type} (out binders leaf : OTerm α) : Formula α :=
  recGraph (.projection 0) statWitnessWrapStep out binders (Fin.cons leaf Fin.elim0)

def StatWitnessWrapRows : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)),
    (∀ leaf : OTerm α, D B Γ (statWitnessWrapGraph leaf z leaf)) ∧
    (∀ binders d tail leaf inner : OTerm α,
      D B Γ (consGraph binders d tail) →
      D B Γ (statWitnessWrapGraph inner tail leaf) →
      D B Γ (statWitnessWrapGraph (lambdaWitnessTerm inner) binders leaf))

def OpenStatWitnessWrapCons : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders d tail leaf out : OTerm α) (goal : Formula α),
    D B Γ (consGraph binders d tail) →
    D B Γ (statWitnessWrapGraph out binders leaf) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (inner : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (statWitnessWrapGraph inner (tail.relabel j) (leaf.relabel j)) →
      D B Δ (eqn (out.relabel j) (lambdaWitnessTerm inner)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenStatWrappedOwnRun : Prop :=
  ∀ (P other : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders q w r a cert b : OTerm α),
    D B Γ (statLambdaWrapGraph q binders a) →
    D B Γ (statWitnessWrapGraph w binders cert) →
    D B Γ (statLambdaWrapGraph r binders b) →
    D B Γ (programGraph (ownRun P (fullLambdaFallback other)) (suc z) ![a,cert,b]) →
    D B Γ (programGraph (ownRun P (fullLambdaFallback other)) (suc z) ![q,w,r])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatWitnessWrapTargetsV1
