module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralLambdaContextOwnRunProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseRawRunLiftOwnProof

/-! Genuine literal lambda context introduction at the original own-run
machine. The same body certificate is nested once in the original lambda
witness, preserving the child's original positive output. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardTargetsV1
open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D bit)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralLambdaFrameProof (lambdaWitnessTerm)
open NumberedWindowInternalLiteralLambdaContextOwnRunProof (fullLambdaFallback)
open NumberedWindowInternalSparseRawFunctionFrameTargets (frameValueTerm)
open NumberedWindowInternalSparseRawTick (chosenTick)
open NumberedWindowInternalSparseRawTickTargets (stateTerm)
open NumberedWindowInternalSparseRawRun (ownRun)

def OpenLambdaFallbackFrame : Prop :=
  ∀ (other : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binder a child b : OTerm α),
    D B Γ (programGraph (fullLambdaFallback other) (frameValueTerm a child b)
      ![rawLambdaTerm binder a,lambdaWitnessTerm child,rawLambdaTerm binder b])

def OpenLambdaContextTick : Prop :=
  ∀ (P other : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (flag binder a child b : OTerm α),
    D B Γ (programGraph (chosenTick P (fullLambdaFallback other))
      (stateTerm z (frameValueTerm a child b))
      ![stateTerm flag (frameValueTerm (rawLambdaTerm binder a) (lambdaWitnessTerm child) (rawLambdaTerm binder b))])

def OpenLambdaOwnForward : Prop :=
  ∀ (P other : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binder a child b k : OTerm α),
    D B Γ (programGraph (ownRun P (fullLambdaFallback other)) (suc k) ![a,child,b]) →
    D B Γ (programGraph (ownRun P (fullLambdaFallback other)) (suc k)
      ![rawLambdaTerm binder a,lambdaWitnessTerm child,rawLambdaTerm binder b])

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleLambdaOwnForwardTargetsV1
