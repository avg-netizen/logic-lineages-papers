module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.InternalTagArithmeticSyntaxProof

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsFreshTargetsV2

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalCalculus
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (eqn)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalNeutralFactsTargets (D)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2 (typedOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def FAbsFreshComputable : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (σ τ : Ty) (α : Type) (Γ : List (Formula α)) (u a : OTerm α),
    D A.presentation c Γ (typedOn A σ u) →
    D A.presentation c Γ (typedOn A τ a) →
    D A.presentation c Γ (eqn u a) →
    D A.presentation c Γ (computableOn A σ u) →
    D A.presentation c Γ (computableOn A τ a)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsFreshTargetsV2
