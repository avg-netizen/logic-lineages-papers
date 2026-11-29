module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildNumericTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowArithmeticDirectCode (encodeDirectWitness)
open NumberedWindowArithmeticDirectMultisetBits (DirectMultisetWitness)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalDirectCoreNumericTargets (CountFit)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalLiteralHopCarrier (rawWithTarget)
open NumberedWindowInternalSparseAddressPositive (addressPositive)
open NumberedWindowPrimitiveWitnessBits (ReplacementWitness)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatChildPathTargetsV1 (statChildPath)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectTargetsV1 (statDirectWitness)

/-- On every path actually emitted by the selected Stat witness, the
restricted compiled path executes identically to its original path. -/
def StatChildWitnessReplay : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (i cv tv : Program 1) (raw : Program 5) (L : Program 3)
    (part : ReplacementWitness) (w : DirectMultisetWitness),
    statDirectWitness S K Γ part = some w →
    ∀ e ∈ w.inserted,
      evaluate (statChildPath i cv tv raw L) (e.dominator ::ᵥ e.certificate ::ᵥ e.target ::ᵥ nil) =
      evaluate (addressPositive cv tv (rawWithTarget i cv tv raw L) L)
        (e.dominator ::ᵥ e.certificate ::ᵥ e.target ::ᵥ nil)

def StatChildCoreReplay : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (i cv tv : Program 1) (raw : Program 5) (L : Program 3)
    (count : Program 2) (accepts : Nat → Bool) (part : ReplacementWitness) (w : DirectMultisetWitness)
    (source target : Nat),
    ScalarFit i accepts → CountFit count → statDirectWitness S K Γ part = some w →
    evaluate (dCore i (statChildPath i cv tv raw L) count) (source ::ᵥ encodeDirectWitness w ::ᵥ target ::ᵥ nil) =
    evaluate (dCore i (addressPositive cv tv (rawWithTarget i cv tv raw L) L) count)
      (source ::ᵥ encodeDirectWitness w ::ᵥ target ::ᵥ nil)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatChildNumericTargetsV1
