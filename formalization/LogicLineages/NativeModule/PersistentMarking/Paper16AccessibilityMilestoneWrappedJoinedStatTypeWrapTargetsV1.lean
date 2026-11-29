module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackAnnotationOpenTargetsV1

/-! Preserve actual annotation at a reconstructed physical arrow type
through the same genuine binder list as the original raw term. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeWrapTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalListCodecSupportProof (consGraph)
open ID1Completion.InternalRawListRecursion (listRec recGraph)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeEmitter (consOf)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons unary)
open Paper16AccessibilityMilestoneStructuralStackAnnotationTargetsV1 (annType)
open Paper16AccessibilityMilestoneWrappedJoinedStatLambdaWrapTargetsV1 (statLambdaWrapGraph)

def statTypeWrapStep : Program 3 := consOf (.projection 0) (.projection 1)

def statTypeWrap : Program 2 :=
  listRec (.projection 0) statTypeWrapStep

def statTypeWrapGraph {α : Type} (out binders leaf : OTerm α) : Formula α :=
  recGraph (.projection 0) statTypeWrapStep out binders (Fin.cons leaf Fin.elim0)

def StatTypeWrapRows : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α)),
    (∀ leaf : OTerm α, D B Γ (statTypeWrapGraph leaf z leaf)) ∧
    (∀ binders d tail leaf inner : OTerm α,
      D B Γ (consGraph binders d tail) →
      D B Γ (statTypeWrapGraph inner tail leaf) →
      D B Γ (statTypeWrapGraph (rawCons d inner) binders leaf))

def OpenStatTypeWrapCons : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders d tail leaf out : OTerm α) (goal : Formula α),
    D B Γ (consGraph binders d tail) →
    D B Γ (statTypeWrapGraph out binders leaf) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (inner : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (statTypeWrapGraph inner (tail.relabel j) (leaf.relabel j)) →
      D B Δ (eqn (out.relabel j) (rawCons (d.relabel j) inner)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

def OpenStatWrappedAnnotation : Prop :=
  ∀ (F Decl : Program 1) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (binders raw ty leaf leafTy : OTerm α),
    D B Γ (statLambdaWrapGraph raw binders leaf) →
    D B Γ (statTypeWrapGraph ty binders leafTy) →
    D B Γ (unary (annType F Decl) leafTy leaf) →
    D B Γ (unary (annType F Decl) ty raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatTypeWrapTargetsV1
