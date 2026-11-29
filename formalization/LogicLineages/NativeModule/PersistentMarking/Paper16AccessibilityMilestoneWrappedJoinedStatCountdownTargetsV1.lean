module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatLabelStepTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressTransitivityTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalOriginalOrderSyntaxProof

/-! Arbitrary strict stamp decreases compose the existing one-label
steps without changing the original Stat child-path program. The
result is an actual object-bound certificate. A fuel upper bound is
a separate subsequent requirement. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (add ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalMatchReductionTargets (suppliedEdge)
open NumberedWindowInternalSparseAddressSingletonTargets (singletonCertificate)
open NumberedWindowInternalSparseRawRunRootTargets (rootWitnessTerm)
open Paper16AccessibilityMilestoneConstructorRuleRowsMarkForwardTargetsV1 (labelOutput lowerPayload)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)

def stampLeast {α : Type} (L : Program 3) (ctx ty head stored bs es stamp a : OTerm α) : Formula α :=
  programGraph L (suc a) ![ctx,ty,labelOutput head stored stamp bs es]

def lowerOne {α : Type} (path : Program 3) (ctx ty head stored bs es stamp src dst : OTerm α) : Formula α :=
  let q := labelOutput head stored (suc stamp) bs es
  let r := labelOutput head stored stamp bs es
  accepts path (addressTerm ctx ty src)
    (singletonCertificate dst q (rootWitnessTerm lowerPayload) r) (addressTerm ctx ty dst)

def StampLeastInScope (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (L : Program 3)
    (ctx ty head stored bs es : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (stamp : OTerm β) (goal : Formula β),
    (∀ h ∈ Γ, h.relabel j ∈ Δ) →
    (∀ (γ : Type) (k : β → γ) (Ω : List (Formula γ)) (a : OTerm γ),
      (∀ h ∈ Δ, h.relabel k ∈ Ω) →
      D B Ω (stampLeast L ((ctx.relabel j).relabel k) ((ty.relabel j).relabel k)
        ((head.relabel j).relabel k) ((stored.relabel j).relabel k) ((bs.relabel j).relabel k)
        ((es.relabel j).relabel k) (stamp.relabel k) a) → D B Ω (goal.relabel k)) →
    D B Δ goal

def LowerOneInScope (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α)) (L path : Program 3)
    (ctx ty head stored bs es : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (stamp src dst : OTerm β),
    (∀ h ∈ Γ, h.relabel j ∈ Δ) →
    D B Δ (stampLeast L (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
      (bs.relabel j) (es.relabel j) (suc stamp) src) →
    D B Δ (stampLeast L (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
      (bs.relabel j) (es.relabel j) stamp dst) →
    D B Δ (lowerOne path (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
      (bs.relabel j) (es.relabel j) stamp src dst)

def OpenLowerCountdown : Prop :=
  ∀ (i cv tv : Program 1) (middle : Program 5) (L : Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (ctx ty head stored bs es low high a b : OTerm α),
    let path := statChildPath i cv tv middle L
    StampLeastInScope B Γ L ctx ty head stored bs es →
    LowerOneInScope B Γ L path ctx ty head stored bs es →
    D B Γ (ltF low high) →
    D B Γ (stampLeast L ctx ty head stored bs es high a) →
    D B Γ (stampLeast L ctx ty head stored bs es low b) →
    D B Γ (suppliedEdge path (addressTerm ctx ty a) (addressTerm ctx ty b))

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV1
