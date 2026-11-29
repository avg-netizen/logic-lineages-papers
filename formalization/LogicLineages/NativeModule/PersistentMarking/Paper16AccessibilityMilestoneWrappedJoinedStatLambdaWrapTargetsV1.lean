module

public import LogicLineages.PersistentMarking.NumberedWindowInternalLiteralBetaLeafOpenProof
public import LogicLineages.PersistentMarking.NumberedWindowInternalFreshProbeEmitterDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalRawListRecursionDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalListCodecSupportProof

/-! Install literal enclosing lambda binders with the original
physical list recursor and the original raw node constructor. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (constantZero)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursion (listRec recGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralBetaLeafOpenProof (rawLambdaTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)

def statLambdaWrapStep : Program 3 :=
  consOf (literal 3 2) (consOf (.projection 0) (consOf (.projection 1) (constantZero 3)))

def statLambdaWrap : Program 2 :=
  listRec (.projection 0) statLambdaWrapStep

def statLambdaWrapGraph {α : Type} (out binders body : OTerm α) : Formula α :=
  recGraph (.projection 0) statLambdaWrapStep out binders (Fin.cons body Fin.elim0)

def StatLambdaWrapRows : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)),
    (∀ body : OTerm α, D B Γ (statLambdaWrapGraph body z body)) ∧
    (∀ binders d tail body inner : OTerm α,
      D B Γ (consGraph binders d tail) →
      D B Γ (statLambdaWrapGraph inner tail body) →
      D B Γ (statLambdaWrapGraph (rawLambdaTerm d inner) binders body))

def OpenStatLambdaWrapCons : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders d tail body out : OTerm α) (goal : Formula α),
    D B Γ (consGraph binders d tail) →
    D B Γ (statLambdaWrapGraph out binders body) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (inner : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (statLambdaWrapGraph inner (tail.relabel j) (body.relabel j)) →
      D B Δ (eqn (out.relabel j) (rawLambdaTerm (d.relabel j) inner)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
