module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsTargetsV12
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneRawDepthProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackFrameInstanceProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneStructuralStackPushBoundProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesTypedAccessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesOrderProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneOpenRowsProofV3
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyProofV4
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedPushProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedBoundProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedDepthProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedBoundaryProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedRankProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedBagsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedAccessProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedOrderProofV1

/-! Shared typed slot selector in all three constructor coordinate programs.
Frozen target SHA-256
68deeba9135d8b45a74c89faeaa4a565a96fc1c9eb08ecc4efcbed5ede6c9d7b.
The seven residual fields are unchanged. Source slot calibration still belongs
to the actual chosen slotGuard; no such calibration follows from this generic join. -/

public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV11

open LogicLineages.OrdinalComparison.TerminationOrdering
open ID1Completion.InternalControlGraph (programGraph)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV12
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
open Paper16AccessibilityMilestoneOpenRowsProofV3 (exact_AllTermsFromOpenRows)

attribute [local irreducible] programGraph selectedStack selectedOrderedConstructors selectedSlotLeast
  Paper16AccessibilityMilestoneStructuralStackFrameTargetsV1.frameInstanceCore
  Paper16AccessibilityMilestoneStructuralStackCursorTargetsV1.cursorSeed
  Paper16AccessibilityMilestoneStructuralStackValidatedPushTargetsV1.validatedPush

set_option maxHeartbeats 20000 in
theorem exact_SelectedOpenRows : Paper16AccessibilityMilestoneSelectedProgramsTargetsV12.SelectedOpenRows := by
  intro S K W A L₀ U c slotGuard bt seed baseFuel extrasFuel cfg guard joined typing bound lam shapeLaw beta rows
  let originalCfg : Paper16AccessibilityMilestoneSelectedProgramsTargetsV10.SelectedBoundWindow A slotGuard :=
    ⟨cfg.s,cfg.X,cfg.inner,cfg.T,cfg.V₀,cfg.M,cfg.slotGuard_eq,cfg.scalar_eq,cfg.least_eq,
      cfg.types_eq,cfg.guards,cfg.selected,cfg.observer⟩
  exact Paper16AccessibilityMilestoneSelectedAssemblyProofV4.exact_AssembleRows
    S K W A L₀ U c (selectedStack A slotGuard seed)
    (selectedOrderedConstructors A slotGuard baseFuel extrasFuel) (headRankBound S K) bt
    (Paper16AccessibilityMilestoneSelectedBoundProofV1.exact_SelectedBound S K W A slotGuard seed)
    (Paper16AccessibilityMilestoneSelectedDepthProofV1.exact_SelectedDepth S K W A c slotGuard seed)
    (Paper16AccessibilityMilestoneSelectedBoundaryProofV1.exact_SelectedBoundary S K W A c slotGuard seed)
    (Paper16AccessibilityMilestoneSelectedRankProofV1.exact_SelectedRank S K W A c slotGuard seed baseFuel extrasFuel)
    (Paper16AccessibilityMilestoneSelectedBagsProofV1.exact_SelectedBags S K W A c slotGuard seed baseFuel extrasFuel)
    (Paper16AccessibilityMilestoneSelectedAccessProofV1.exact_SelectedAccess S K W A L₀ U c slotGuard seed baseFuel extrasFuel guard joined typing)
    (Paper16AccessibilityMilestoneSelectedOrderProofV1.exact_SelectedOrder S K W A c slotGuard seed baseFuel extrasFuel)
    bound lam shapeLaw beta
    (Paper16AccessibilityMilestoneSelectedPushProofV1.exact_SelectedPush
      S K W A c slotGuard seed originalCfg typing) rows


set_option maxHeartbeats 20000 in
theorem exact_SelectedAllTerms : Paper16AccessibilityMilestoneSelectedProgramsTargetsV12.SelectedAllTerms := by
  intro S K W A L₀ U c slotGuard bt seed baseFuel extrasFuel cfg closed guard joined typing bound lam general
    shapeLaw beta allTerms rows
  exact exact_AllTermsFromOpenRows S K W A L₀ U c closed guard joined general allTerms
    (selectedStack A slotGuard seed) (selectedOrderedConstructors A slotGuard baseFuel extrasFuel)
    (headRankBound S K) bt
    (exact_SelectedOpenRows S K W A L₀ U c slotGuard bt seed baseFuel extrasFuel cfg
      guard joined typing bound lam shapeLaw beta rows)

#print axioms exact_SelectedOpenRows
#print axioms exact_SelectedAllTerms

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedProgramsProofV11
