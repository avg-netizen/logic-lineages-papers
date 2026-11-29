module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesInvariantTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopySourceTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram List.Vector
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (Slots)
open NumberedWindowDomain (InWindow)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowPrimary (Primary)
open NumberedWindowScalarAlgorithm (scalar)
open NumberedWindowSyntax (NArgs NTerm ownerCopies)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (canonicalLower)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyGuardTargetsV1 (allCopyRelations)

/-- Re-typing a lower self-copy to the selected argument type leaves rank,
base, and extras fixed at the actual canonical representatives. -/
def CanonicalSelfCopiesLower : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (i : Program 1) (W L : Program 3)
    (Q : ConstructorPrograms) (f : Head) (τ : Ty) (k : Nat) (bs es : NArgs)
    (domains : List Ty) (src : NTerm) (codes : List Nat),
    DecisionSourceUniverse.Closed K →
    ScalarFit i (scalar (fixed S K)) →
    ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    Q.rank = headRank S K →
    Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false →
    InWindow S K (finiteC Γ) τ (.numbered f τ (k+1) bs es) →
    Primary S K (finiteC Γ) τ (.numbered f τ (k+1) bs es) src →
    (∀ q ∈ (ownerCopies f k bs es domains).toList, InWindow S K (finiteC Γ) q.type q) →
    Slots S K Γ (ownerCopies f k bs es domains) codes →
    evaluate (allCopyRelations (canonicalLower i (guardedChildLeast W L) (K.map encodeTy) Q))
      (numbersNumber (codes.insertionSort (· ≤ ·)) ::ᵥ sourceAddress Γ τ src ::ᵥ nil) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsCopySourceTargetsV1
