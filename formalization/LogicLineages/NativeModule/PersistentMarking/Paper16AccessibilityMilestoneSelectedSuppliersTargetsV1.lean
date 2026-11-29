module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneSelectedAssemblyTargetsV1

/-! Exact concrete suppliers factored only to bound native kernel checking.
The frozen selected V10 programs and all original residual rows are unchanged. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedSuppliersTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow CarrierTypingCases)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowArithmeticTyCode (encodeTy)
open Paper16AccessibilityMilestoneSelectedProgramsTargetsV10
open Paper16AccessibilityMilestoneRawDepthTargetsV3 (DepthRows)
open Paper16AccessibilityMilestoneStructuralStackTargetsV2 (StackBoundaryRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (RankLabelRows constructorHead headRankBound)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (BagTotalRows constructorArgument)
open Paper16AccessibilityMilestoneConstructorCoordinatesAccessTargetsV1 (BagAccessRows)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (BelowRows)
open Paper16AccessibilityMilestoneTypedRowsTargetsV2 (windowApp JoinedAt)

def SelectedBound : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (slotGuard : Program 3) (seed : Program 2),
    (selectedStack A slotGuard seed).bound =
      Paper16AccessibilityMilestoneBoundNeutralTargetsV2.boundSource

def SelectedDepth : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3) (seed : Program 2),
    DepthRows A c (selectedStack A slotGuard seed)

def SelectedBoundary : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3) (seed : Program 2),
    StackBoundaryRows A c (selectedStack A slotGuard seed)

def SelectedRank : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3)
    (seed baseFuel extrasFuel : Program 2),
    RankLabelRows A c (selectedStack A slotGuard seed)
      (selectedOrderedConstructors A slotGuard baseFuel extrasFuel) (headRankBound S K)

def SelectedBags : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3)
    (seed baseFuel extrasFuel : Program 2),
    BagTotalRows A c (selectedStack A slotGuard seed)
      (selectedOrderedConstructors A slotGuard baseFuel extrasFuel)

def SelectedAccess : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (L₀ : Program 3) (U : Program 2) (c : Nat)
    (slotGuard : Program 3) (seed baseFuel extrasFuel : Program 2)
    (guard : A.probes.applicationGuard = windowApp A)
    (joined : JoinedAt A L₀ U c) (typing : CarrierTypingCases A c),
    BagAccessRows A c (selectedStack A slotGuard seed)
      (selectedOrderedConstructors A slotGuard baseFuel extrasFuel)

def SelectedOrder : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy)
    (A : InstalledWindow S K W) (c : Nat) (slotGuard : Program 3)
    (seed baseFuel extrasFuel : Program 2),
    BelowRows A c (selectedStack A slotGuard seed)
      (selectedOrderedConstructors A slotGuard baseFuel extrasFuel) (headRankBound S K)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneSelectedSuppliersTargetsV1
