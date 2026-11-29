module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
public import LogicLineages.PersistentMarking.NumberedWindowInternalSparseAddressPositiveOpenTargets

/-! The finite source-type choice for the canonical application operands. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTypingTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus ID1Completion.InternalGraphComposition
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseAddressPositiveOpenTargets (addressReport)
open NumberedWindowInternalSparsePathEnvelopeTargets (rawCons)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn typedOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)

def CanonicalApplicationOperandTypes : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (τ : Ty), CarrierTypingCases A c →
    ∀ (α : Type) (Γ : List (Formula α)) (q ctx ty raw dom cod f a : OTerm α) (goal : Formula α),
      let x := addressTerm ctx (rawCons dom cod) f
      let u := addressTerm ctx dom a
      D A.presentation c Γ (typedOn A τ q) →
      D A.presentation c Γ (addressReport q ctx ty raw) →
      D A.presentation c Γ (eqn ty cod) →
      D A.presentation c Γ (carrierOn A c x) →
      D A.presentation c Γ (carrierOn A c u) →
      (∀ σ : Ty, (.arrow σ τ : Ty) ∈ K →
        D A.presentation c (typedOn A (.arrow σ τ) x :: Γ) (typedOn A σ u) →
        D A.presentation c (typedOn A (.arrow σ τ) x :: Γ) goal) →
      D A.presentation c Γ goal

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneRawDepthChildTypingTargetsV1
