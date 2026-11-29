module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectCalibrationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsLabelRawReportTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualContextGuard ActualTypeGuard)
open NumberedWindowInternalSparseApplicationFrontendTargets (ActualScalarCalibration)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration ActualRawCalibration packedRaw)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowTypedProbe (typed)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt)
open Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardTargetsV1 (RawGuardBranch)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (compiledSelect)

/-- A positive Select root retains its original ordered five-field tape.
The two validated outer callbacks give the precise source scope. -/
def selectRaw (cv tv : Program 1) (test raw : Program 5) : Program 5 :=
  branch (scopedLabelTest cv tv) raw
    (conjunction raw (branch (rawRootAt 2 3) (literal 5 1) test))

def SelectRawOpen : Prop :=
  ∀ (cv tv : Program 1) (test raw : Program 5) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (xs : Fin 5 → OTerm α),
    (Nonempty (Derivation B Γ (programGraph (selectRaw cv tv test raw) (suc z) xs)) →
      Nonempty (Derivation B Γ (programGraph raw (suc z) xs)) ∧
      (Nonempty (Derivation B Γ (programGraph (scopedLabelTest cv tv) (suc z) xs)) →
        Nonempty (Derivation B Γ (programGraph (rawRootAt 2 3) (suc z) xs)) →
        Nonempty (Derivation B Γ (programGraph test (suc z) xs)))) ∧
    (Nonempty (Derivation B Γ (programGraph raw (suc z) xs)) →
      RawGuardBranch B Γ (rawRootAt 2 3) test xs →
      Nonempty (Derivation B Γ (programGraph (selectRaw cv tv test raw) (suc z) xs)))

def NumericSelectCheck : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (cv tv i : Program 1) (W L : Program 3) (H : Program 2)
    (Q : ConstructorPrograms),
    DecisionSourceUniverse.Closed K → ActualContextGuard cv → ActualTypeGuard tv →
    ActualScalarCalibration (fixed S K) i → ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    (∀ ty p, evaluate H (ty ::ᵥ p ::ᵥ nil) = (typed (fixed S K) ty p).toNat) →
    Q.rank = headRank S K →
    Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false →
    ∀ ctx ty q w r,
      let xs := ctx ::ᵥ ty ::ᵥ q ::ᵥ w ::ᵥ r ::ᵥ nil
      packedRaw S.entries (fixed S K) ctx ty q w r = true →
      evaluate (scopedLabelTest cv tv) xs ≠ 0 → evaluate (rawRootAt 2 3) xs ≠ 0 →
      evaluate (compiledSelect i L (guardedChildLeast W L) K Q H) xs = 1

def SelectRawCalibration : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (cv tv i : Program 1) (W L : Program 3) (H : Program 2)
    (Q : ConstructorPrograms) (raw : Program 5),
    DecisionSourceUniverse.Closed K → ActualContextGuard cv → ActualTypeGuard tv →
    ActualScalarCalibration (fixed S K) i → ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    (∀ ty p, evaluate H (ty ::ᵥ p ::ᵥ nil) = (typed (fixed S K) ty p).toNat) →
    Q.rank = headRank S K →
    Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false →
    ActualRawCalibration S.entries (fixed S K) raw →
    ActualRawCalibration S.entries (fixed S K)
      (selectRaw cv tv (compiledSelect i L (guardedChildLeast W L) K Q H) raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectRawTargetsV1
