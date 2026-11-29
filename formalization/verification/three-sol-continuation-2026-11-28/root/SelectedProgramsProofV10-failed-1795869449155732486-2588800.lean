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

open FirstOrder Language
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (DepthRows)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (StackBoundaryRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (RankLabelRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (BagTotalRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesAccessTargetsV1 (BagAccessRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (BelowRows)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp JoinedAt)

private theorem selectedBound (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (slotGuard : Program 3) (seed : Program 2) :
    (selectedStack A slotGuard seed).bound =
      Paper16AccessibilityMilestoneBoundNeutralTargetsV2.boundSource := rfl

private theorem selectedDepth (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3) (seed : Program 2) :
    DepthRows A c (selectedStack A slotGuard seed) :=
  exact_RawStackDepthRows S K W A (selectedStack A slotGuard seed) rfl c

private theorem selectedBoundary (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3) (seed : Program 2) :
    StackBoundaryRows A c (selectedStack A slotGuard seed) := by
  have stack := exact_FrameInstanceBoundary S K W A c seed constructorHead
    (constructorArgument A.scalar (selectedSlotLeast A slotGuard) (K.map encodeTy))
  exact { instFree := stack.instFree, instBottom := stack.instBottom,
    instEmpty := stack.instEmpty, emptyBound := stack.emptyBound }

private theorem selectedRank (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3)
    (seed baseFuel extrasFuel : Program 2) :
    RankLabelRows A c (selectedStack A slotGuard seed)
      (selectedOrderedConstructors A slotGuard baseFuel extrasFuel) (headRankBound S K) :=
  exact_ConstructorRankLabelRows S K W A _ _ rfl rfl rfl rfl c

private theorem selectedBags (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3)
    (seed baseFuel extrasFuel : Program 2) :
    BagTotalRows A c (selectedStack A slotGuard seed)
      (selectedOrderedConstructors A slotGuard baseFuel extrasFuel) :=
  exact_ConstructorBagTotalRows S K W A _ _ c

private theorem selectedAccess (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (slotGuard : Program 3) (seed baseFuel extrasFuel : Program 2)
    (guard : A.probes.applicationGuard = windowApp A)
    (joined : JoinedAt A L₀ U c) (typing : CarrierTypingCases A c) :
    BagAccessRows A c (selectedStack A slotGuard seed)
      (selectedOrderedConstructors A slotGuard baseFuel extrasFuel) :=
  exact_ConstructorBagAccessRowsAt S K W A L₀ (selectedSlotLeast A slotGuard) U c _ _
    guard joined typing rfl rfl rfl

private theorem selectedOrder (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3)
    (seed baseFuel extrasFuel : Program 2) :
    BelowRows A c (selectedStack A slotGuard seed)
      (selectedOrderedConstructors A slotGuard baseFuel extrasFuel) (headRankBound S K) :=
  exact_ConstructorBelowRows S K W A c _ _ (headRankBound S K) baseFuel extrasFuel
    (selectedRank S K W A c slotGuard seed baseFuel extrasFuel) rfl rfl rfl

set_option maxHeartbeats 20000 in
theorem exact_SelectedOpenRows : SelectedOpenRows := by
  intro S K W A L₀ U c slotGuard bt seed baseFuel extrasFuel cfg guard joined typing bound lam shapeLaw beta rows
  exact Paper16AccessibilityMilestoneSelectedAssemblyProofV1.exact_AssembleRows
    S K W A L₀ U c (selectedStack A slotGuard seed)
    (selectedOrderedConstructors A slotGuard baseFuel extrasFuel) (headRankBound S K) bt
    (selectedBound S K W A slotGuard seed)
    (selectedDepth S K W A c slotGuard seed)
    (selectedBoundary S K W A c slotGuard seed)
    (selectedRank S K W A c slotGuard seed baseFuel extrasFuel)
    (selectedBags S K W A c slotGuard seed baseFuel extrasFuel)
    (selectedAccess S K W A L₀ U c slotGuard seed baseFuel extrasFuel guard joined typing)
    (selectedOrder S K W A c slotGuard seed baseFuel extrasFuel)
    bound lam shapeLaw beta
    (Paper16AccessibilityMilestoneSelectedPushProofV1.exact_SelectedPush
      S K W A c slotGuard seed cfg typing) rows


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
