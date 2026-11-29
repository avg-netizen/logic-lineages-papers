module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressSingletonTargets
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparsePositiveHeadDecompositionTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalFiniteBlocksDefinitions
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalAdditionLawsProof

/-! Adjacent-stamp calls determine literal hop heads. The countdown returns
their ordinary sparse cons path and its bound at the positive stamp difference. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAdditionLawsProof (add)
open ID1Completion.InternalFiniteBlocks (block)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalOriginalOrderSyntaxProof (ltF)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowComputabilityFormulaTargets (accepts)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalLiteralRootDispatchOpenProof (D)
open NumberedWindowInternalSparsePathAdvanceTargets (actualCalls)
open NumberedWindowInternalSparsePathEnvelopeTargets (unary rawCons hopCodeTerm)
open NumberedWindowInternalSparsePositiveHeadDecompositionTargets (positiveAt)
open Paper16AccessibilityMilestoneCommonTupleStatRepeatTargetsV1 (statRepeat)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath nonStatRaw)
open Paper16AccessibilityMilestoneWrappedJoinedStatCountdownTargetsV2 (stampLeast StampLeastInScope)

def OpenStatPositivePrependLiteral : Prop :=
  ∀ (raw : Program 5) (L : Program 3) (B : Positive (Fin 1)) (α : Type) (Γ : List (Formula α))
    (ctx ty src mid dst q w r tail : OTerm α),
    D B Γ (actualCalls raw L ctx ty src mid q w r) →
    D B Γ (positiveAt raw L ctx ty mid tail dst) →
    D B Γ (positiveAt raw L ctx ty src (rawCons (hopCodeTerm mid q w r) tail) dst)

def BoundedLowerOneInScope (B : Positive (Fin 1)) {α : Type} (Γ : List (Formula α))
    (observer : Program 3) (raw : Program 5) (L : Program 3) (ctx ty head stored bs es hopBound : OTerm α) : Prop :=
  ∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (stamp src dst : OTerm β) (goal : Formula β),
    (∀ f ∈ Γ, f.relabel j ∈ Δ) →
    D B Δ (stampLeast observer (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
      (bs.relabel j) (es.relabel j) (suc stamp) src) →
    D B Δ (stampLeast observer (ctx.relabel j) (ty.relabel j) (head.relabel j) (stored.relabel j)
      (bs.relabel j) (es.relabel j) stamp dst) →
    (∀ (γ : Type) (k : β → γ) (Ω : List (Formula γ)) (q w r : OTerm γ),
      (∀ f ∈ Δ, f.relabel k ∈ Ω) →
      D B Ω (actualCalls raw L ((ctx.relabel j).relabel k) ((ty.relabel j).relabel k)
        (src.relabel k) (dst.relabel k) q w r) →
      D B Ω (ltF (hopCodeTerm (dst.relabel k) q w r) (suc ((hopBound.relabel j).relabel k))) →
      D B Ω (goal.relabel k)) →
    D B Δ goal

def boundedPositiveData {α : Type} (raw : Program 5) (L : Program 3)
    (ctx ty src dst count hopBound cert bound : OTerm α) : Formula α :=
  positiveAt raw L ctx ty src cert dst ⊓
    (programGraph statRepeat bound ![count,hopBound] ⊓ ltF cert (suc bound))

def boundedPositiveRow {α : Type} (raw : Program 5) (L : Program 3)
    (ctx ty src dst count hopBound : OTerm α) : Formula (α ⊕ Fin 2) :=
  boundedPositiveData raw L (ctx.relabel Sum.inl) (ty.relabel Sum.inl)
    (src.relabel Sum.inl) (dst.relabel Sum.inl) (count.relabel Sum.inl)
    (hopBound.relabel Sum.inl) (.var (.inr 0)) (.var (.inr 1))

def boundedPositive {α : Type} (raw : Program 5) (L : Program 3)
    (ctx ty src dst count hopBound : OTerm α) : Formula α :=
  block (boundedPositiveRow raw L ctx ty src dst count hopBound)

def OpenStatBoundedPositiveCountdown : Prop :=
  ∀ (observer : Program 3) (raw : Program 5) (L : Program 3) (B : Positive (Fin 1)) (α : Type)
    (Γ : List (Formula α)) (ctx ty head stored bs es low extra src dst hopBound : OTerm α),
    StampLeastInScope B Γ observer ctx ty head stored bs es →
    BoundedLowerOneInScope B Γ observer raw L ctx ty head stored bs es hopBound →
    D B Γ (stampLeast observer ctx ty head stored bs es (add low (suc extra)) src) →
    D B Γ (stampLeast observer ctx ty head stored bs es low dst) →
    D B Γ (boundedPositive raw L ctx ty src dst (suc extra) hopBound)

def OpenStatBoundedLowerCountdown : Prop :=
  ∀ (i cv tv : Program 1) (middle : Program 5) (L observer : Program 3) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (ctx ty head stored bs es low high src dst hopBound : OTerm α)
    (goal : Formula α),
    let raw := rawWithTarget i cv tv (nonStatRaw middle) L
    let path := statChildPath i cv tv middle L
    StampLeastInScope B Γ observer ctx ty head stored bs es →
    BoundedLowerOneInScope B Γ observer raw L ctx ty head stored bs es hopBound →
    D B Γ (unary cv (suc z) ctx) → D B Γ (unary tv (suc z) ty) →
    D B Γ (ltF low high) →
    D B Γ (stampLeast observer ctx ty head stored bs es high src) →
    D B Γ (stampLeast observer ctx ty head stored bs es low dst) →
    (∀ (β : Type) (j : α → β) (Δ : List (Formula β)) (extra cert bound : OTerm β),
      (∀ f ∈ Γ, f.relabel j ∈ Δ) →
      D B Δ (eqn (high.relabel j) (add (low.relabel j) (suc extra))) →
      D B Δ (accepts path (addressTerm (ctx.relabel j) (ty.relabel j) (src.relabel j))
        cert (addressTerm (ctx.relabel j) (ty.relabel j) (dst.relabel j))) →
      D B Δ (programGraph statRepeat bound ![suc extra,hopBound.relabel j]) →
      D B Δ (ltF cert (suc bound)) →
      D B Δ (goal.relabel j)) →
    D B Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneWrappedJoinedStatBoundedCountdownTargetsV1
