module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPushBoundProofV2

public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedPushProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10
open Paper16AccessibilityMilestoneSelectedAssemblyTargetsV1 (BinderPushRow)
open Paper16AccessibilityMilestoneStructuralStackPushBoundProofV2 (exact_ValidatedPushBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open NumberedWindowArithmeticTyCode (encodeTy)

attribute [local irreducible]
  Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1.frameInstanceCore
  Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1.cursorSeed
  Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1.validatedPush

theorem exact_SelectedPush (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3) (seed : Program 2)
    (cfg : SelectedBoundWindow A slotGuard) (typing : CarrierTypingCases A c) :
    BinderPushRow A c (selectedStack A slotGuard seed) := by
  have scalar := cfg.scalar_eq
  rw [cfg.slotGuard_eq] at scalar
  exact exact_ValidatedPushBound S K W A cfg.s cfg.X cfg.inner seed cfg.T cfg.V₀ cfg.M
    constructorHead (constructorArgument A.scalar (selectedSlotLeast A slotGuard) (K.map encodeTy))
    scalar cfg.least_eq cfg.types_eq cfg.guards cfg.selected cfg.observer c typing

#print axioms exact_SelectedPush
end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedPushProofV1
