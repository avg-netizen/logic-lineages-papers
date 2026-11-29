module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV10
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPushBoundProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedAccessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedPushProofV1

/-! Shared typed slot selector in all three constructor coordinate programs.
Frozen target SHA-256
68deeba9135d8b45a74c89faeaa4a565a96fc1c9eb08ecc4efcbed5ede6c9d7b.
The seven residual fields are unchanged. Source slot calibration still belongs
to the actual chosen slotGuard; no such calibration follows from this generic join. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV10

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10
open Paper16AccessibilityMilestoneRawDepthProofV3 (exact_RawStackDepthRows)
open Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1 (exact_FrameInstanceBoundary)
open Paper16AccessibilityMilestoneStructuralStackPushBoundProofV2 (exact_ValidatedPushBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesProofV1 (exact_ConstructorRankLabelRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1 (exact_ConstructorBagTotalRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedAccessProofV1 (exact_ConstructorBagAccessRowsAt)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2 (exact_ConstructorBelowRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead headRankBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument)
open NumberedWindowArithmeticTyCode (encodeTy)
open Paper16AccessibilityMilestoneBetaTargetProgramTargetsV3 (betaProgram)
open Paper16AccessibilityMilestoneOpenRowsProofV2 (exact_AllTermsFromOpenRows)

attribute [local irreducible] programGraph
  Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1.frameInstanceCore
  Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1.cursorSeed
  Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1.validatedPush

set_option maxHeartbeats 20000 in
theorem exact_SelectedOpenRows : SelectedOpenRows := by
  run_tac do
    dbg_trace "selected: intro"
    pure ()
  intro S K W A L₀ U c slotGuard bt seed baseFuel extrasFuel cfg guard joined typing bound lam shapeLaw beta rows
  let slotLeast := selectedSlotLeast A slotGuard
  let P := selectedStack A slotGuard seed
  let Q := selectedOrderedConstructors A slotGuard baseFuel extrasFuel
  run_tac do
    dbg_trace "selected: depth"
    pure ()
  have depth := exact_RawStackDepthRows S K W A P rfl c
  run_tac do
    dbg_trace "selected: stack"
    pure ()
  have stack := exact_FrameInstanceBoundary S K W A c seed constructorHead
    (constructorArgument A.scalar slotLeast (K.map encodeTy))
  run_tac do
    dbg_trace "selected: rank/bags"
    pure ()
  have stackForP : Paper16AccessibilityMilestoneStructuralStackTargetsV2.StackBoundaryRows A c P := {
    instFree := stack.instFree
    instBottom := stack.instBottom
    instEmpty := stack.instEmpty
    emptyBound := stack.emptyBound
  }
  have rank := exact_ConstructorRankLabelRows S K W A P Q rfl rfl rfl rfl c
  have bags := exact_ConstructorBagTotalRows S K W A P Q c
  have access := exact_ConstructorBagAccessRowsAt S K W A L₀ slotLeast U c P Q
    guard joined typing rfl rfl rfl
  have ordered := exact_ConstructorBelowRows S K W A c P Q (headRankBound S K)
    baseFuel extrasFuel rank rfl rfl rfl
  run_tac do
    dbg_trace "selected: push"
    pure ()
  have push := Paper16AccessibilityMilestoneSelectedPushProofV1.exact_SelectedPush
    S K W A c slotGuard seed cfg typing
  run_tac do
    dbg_trace "selected: abstract assembly"
    pure ()
  exact Paper16AccessibilityMilestoneSelectedAssemblyProofV1.exact_AssembleRows
    S K W A L₀ U c P Q (headRankBound S K) bt rfl depth stackForP rank bags access ordered
    bound lam shapeLaw beta push rows


set_option maxHeartbeats 20000 in
theorem exact_SelectedAllTerms : SelectedAllTerms := by
  intro S K W A L₀ U c slotGuard bt seed baseFuel extrasFuel cfg closed guard joined typing bound lam general
    shapeLaw beta allTerms rows
  exact exact_AllTermsFromOpenRows S K W A L₀ U c closed guard joined general allTerms
    (selectedStack A slotGuard seed) (selectedOrderedConstructors A slotGuard baseFuel extrasFuel)
    (headRankBound S K) bt
    (exact_SelectedOpenRows S K W A L₀ U c slotGuard bt seed baseFuel extrasFuel cfg
      guard joined typing bound lam shapeLaw beta rows)

#print axioms exact_SelectedOpenRows
#print axioms exact_SelectedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV10
