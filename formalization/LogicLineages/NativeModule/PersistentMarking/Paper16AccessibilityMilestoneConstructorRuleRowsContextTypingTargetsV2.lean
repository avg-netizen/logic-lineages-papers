module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypingTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalAccessibilityRules (edge)
open ID1Completion.InternalGraphComposition (OTerm)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (carrierOn typedOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)

def OpenPositiveTypeClash : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (ρ τ : Ty), ρ ≠ τ → ∀ (α : Type) (Γ : List (Formula α)) (a b : OTerm α),
    D A.presentation c Γ (typedOn A ρ a) → D A.presentation c Γ (typedOn A τ b) →
    D A.presentation c Γ (edge A.presentation false c a b) →
    D A.presentation c Γ (⊥ : Formula α)

def OpenPositiveTypedBack : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat), CarrierTypingCases A c → ∀ (τ : Ty) (α : Type) (Γ : List (Formula α)) (a b : OTerm α),
    D A.presentation c Γ (carrierOn A c a) →
    D A.presentation c Γ (typedOn A τ b) →
    D A.presentation c Γ (edge A.presentation false c a b) →
    D A.presentation c Γ (typedOn A τ a)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextTypingTargetsV2
