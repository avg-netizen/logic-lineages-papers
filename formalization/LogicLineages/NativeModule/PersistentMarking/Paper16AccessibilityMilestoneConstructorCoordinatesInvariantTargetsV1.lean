module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1

/-! Original typed primary exchange preserves the executed constructor
coordinates of the exact source program tuple. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantTargetsV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowDomain (InWindow)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowPrimary (Primary)
open NumberedWindowScalarAlgorithm (scalar)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)

structure EqualConstructorCoordinates (S : Spine.Signature) (K : List Ty) (i : Program 1)
    (slotLeast : Program 3) (x y : Nat) : Prop where
  rank : run (headRank S K) x = run (headRank S K) y
  ordinary : run ordinaryHeader x = run ordinaryHeader y
  numbered : run numberedHeader x = run numberedHeader y
  label : run numberedHeader x = 1 → run finiteLabelValue x = run finiteLabelValue y
  scratch : ∀ extras : Bool,
    run (scratchBag i slotLeast (K.map encodeTy) extras) x =
    run (scratchBag i slotLeast (K.map encodeTy) extras) y
  coordinate : ∀ extras : Bool,
    run (coordinateBag i slotLeast (K.map encodeTy) extras) x =
    run (coordinateBag i slotLeast (K.map encodeTy) extras) y

def OrdinaryPrimaryCoordinates : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3)
    (f : Head) (bs : NArgs) (r : NTerm),
    DecisionSourceUniverse.Closed K →
    ScalarFit i (scalar (fixed S K)) →
    ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    InWindow S K (finiteC Γ) f.result (.ordinary f bs) →
    Primary S K (finiteC Γ) f.result (.ordinary f bs) r →
    EqualConstructorCoordinates S K i (guardedChildLeast W L)
      (sourceAddress Γ f.result (.ordinary f bs)) (sourceAddress Γ f.result r)

def NumberedPrimaryCoordinates : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3)
    (f : Head) (τ : Ty) (k : Nat) (bs es : NArgs) (r : NTerm),
    DecisionSourceUniverse.Closed K →
    ScalarFit i (scalar (fixed S K)) →
    ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    InWindow S K (finiteC Γ) τ (.numbered f τ k bs es) →
    Primary S K (finiteC Γ) τ (.numbered f τ k bs es) r →
    EqualConstructorCoordinates S K i (guardedChildLeast W L)
      (sourceAddress Γ τ (.numbered f τ k bs es)) (sourceAddress Γ τ r)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantTargetsV1
