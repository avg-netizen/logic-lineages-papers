module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectApplicationNumericTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowConstructorArgumentAddresses
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowConstructorSelectComputabilityTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectSourceApplicationTargetsV2

open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowConstructorArgumentAddresses (slot Slots)
open NumberedWindowDomain (InWindow)
open NumberedWindowApplicationTargets (ArgsWindow)
open NumberedWindowSyntax (NTerm NArgs applications)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectApplicationNumericTargetsV1 (addressedApplications)
open Spine (ArrowPrefix)

/-- The whole original finite left-associated Select application tuple,
on the actual quotient addresses of its original raw operands. -/
def SelectAddressedApplications : Prop :=
  ∀ (S : Spine.Signature) (K Γ domains : List Ty) (τ : Ty) (q : NTerm) (n : NArgs) (r : NTerm),
    DecisionSourceUniverse.Closed K →
    InWindow S K (finiteC Γ) (ArrowPrefix domains τ) q →
    ArgsWindow S K (finiteC Γ) domains n →
    applications q n = some r →
    ∃ function args result, slot S K Γ q = some function ∧ Slots S K Γ n args ∧
      slot S K Γ r = some result ∧ addressedApplications (fixed S K) function args = some result

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectSourceApplicationTargetsV2
