module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSourceBagTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesRankNumericTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowConstructorHeadProfileTargets

/-! Numeric source constructor profiles at actual sparse addresses. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowAtomicPositiveTargets (packedAddress)
open NumberedWindowConstructorArgumentAddresses (Slots)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowScalarAlgorithm (scalar)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)

def sourceAddress (Γ : List Ty) (τ : Ty) (q : NTerm) : Nat :=
  packedAddress (pack (Γ.map encodeTy)) (encodeTy τ) (encodeTerm q)

structure NumericSourceProfile (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (slotLeast : Program 3)
    (x : Nat) (f : Head) (label : Option Nat) (bs es : NArgs) : Prop where
  rank : run (headRank S K) x = (Spine.classRank S f).getD 0
  header : match label with
    | none => run ordinaryHeader x = 1 ∧ run numberedHeader x = 0
    | some k => run ordinaryHeader x = 0 ∧ run numberedHeader x = 1 ∧ run finiteLabelValue x = k
  base : ∃ codes, Slots S K Γ bs codes ∧
    let sorted := codes.insertionSort (· ≤ ·)
    run (scratchBag i slotLeast (K.map encodeTy) false) x = numbersNumber sorted ∧
    run (coordinateBag i slotLeast (K.map encodeTy) false) x = pack sorted
  extras : ∃ codes, Slots S K Γ es codes ∧
    let sorted := codes.insertionSort (· ≤ ·)
    run (scratchBag i slotLeast (K.map encodeTy) true) x = numbersNumber sorted ∧
    run (coordinateBag i slotLeast (K.map encodeTy) true) x = pack sorted

def OrdinarySourceProfile : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3) (f : Head) (bs : NArgs),
    DecisionSourceUniverse.Closed K →
    ScalarFit i (scalar (fixed S K)) →
    ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    InWindow S K (finiteC Γ) f.result (.ordinary f bs) →
    NumericSourceProfile S K Γ i (guardedChildLeast W L)
      (sourceAddress Γ f.result (.ordinary f bs)) f none bs .nil

def NumberedSourceProfile : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3) (f : Head)
    (τ : Ty) (k : Nat) (bs es : NArgs),
    DecisionSourceUniverse.Closed K →
    ScalarFit i (scalar (fixed S K)) →
    ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    InWindow S K (finiteC Γ) τ (.numbered f τ k bs es) →
    NumericSourceProfile S K Γ i (guardedChildLeast W L)
      (sourceAddress Γ τ (.numbered f τ k bs es)) f (some k) bs es

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1
