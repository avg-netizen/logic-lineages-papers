module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowBindingTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCalibrationTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowDomain (InWindow)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowPrimary (Primary)
open NumberedWindowScalarAlgorithm (scalar)
open NumberedWindowSyntax (NTerm NArgs substitute openNumbered)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsFAbsArgumentTargetsV1 (fAbsArgumentsCheck)

def FAbsArgumentCalibration : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3)
    (f : Head) (σ τ : Ty) (k : Nat) (bs es : NArgs) (u x y : NTerm) (arg : Nat),
    let owner := NTerm.numbered f (.arrow σ τ) (k+1) bs es
    let instance_ := substitute (.cons u .nil) 0 (openNumbered f σ τ k bs es)
    DecisionSourceUniverse.Closed K →
    ScalarFit i (scalar (fixed S K)) →
    ActualPackedWindow (fixed S K) W → ActualLeastCalibration (fixed S K) L →
    InWindow S K (finiteC Γ) (.arrow σ τ) owner → InWindow S K (finiteC Γ) τ instance_ →
    Primary S K (finiteC Γ) (.arrow σ τ) owner x → Primary S K (finiteC Γ) τ instance_ y →
    slot S K Γ u = some arg →
    evaluate (fAbsArgumentsCheck i (guardedChildLeast W L) (K.map encodeTy))
      (sourceAddress Γ τ y ::ᵥ sourceAddress Γ (.arrow σ τ) x ::ᵥ arg ::ᵥ nil) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsFAbsCalibrationTargetsV1
