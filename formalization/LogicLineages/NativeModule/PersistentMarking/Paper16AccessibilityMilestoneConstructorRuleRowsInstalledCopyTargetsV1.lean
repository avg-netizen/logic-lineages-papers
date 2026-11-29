module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledLabelTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchWindowTargets (ProbeTy)
open NumberedWindowInternalFreshProbeParsedEmitterObjectTargets (addressTerm)
open NumberedWindowInternalLiteralCount (permutation)
open NumberedWindowInternalLiteralRootDispatchOpenProof (bit)
open NumberedWindowInternalLiteralRootDispatchNumericProof (guard)
open NumberedWindowInternalNeutralFactsTargets (D)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualContextGuard ActualTypeGuard)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration ActualRawCalibration)
open NumberedWindowInternalSparseRawFunctionFrame (frameSlot)
open NumberedWindowInternalSparseRawTick (rootTest)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowScalarAlgorithm (scalar)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (constructorArgument coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesOrderTargetsV2 (compareConstructors)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (constructorHead headRank)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms smallerOn)
open Paper16AccessibilityMilestoneConstructorRuleRowsCopyReductTargetsV1 (canonicalCopy)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelRaw)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedRuleTargetsV1 (scopedRuleRaw)
open Paper16AccessibilityMilestoneSubstitutionInductionTargetsV2
  (StackPrograms argumentsOn carrierOn typedOn computableOn)
open Paper16AccessibilityMilestoneTargetsV2 (InstalledWindow)

def guardedHeadRules (cv tv i : Program 1) (L slot : Program 3)
    (types : List Nat) (Q : ConstructorPrograms) (raw : Program 5) : Program 5 :=
  scopedLabelRaw cv tv i L slot types Q (scopedRuleRaw cv tv L (canonicalCopy i slot types Q) 3 0 raw)

def GuardedHeadRulesCalibration : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (cv tv i : Program 1) (W L : Program 3)
    (Q : ConstructorPrograms) (raw : Program 5),
    DecisionSourceUniverse.Closed K →
    ActualContextGuard cv →
    ActualTypeGuard tv →
    ScalarFit i (scalar (fixed S K)) →
    ActualPackedWindow (fixed S K) W →
    ActualLeastCalibration (fixed S K) L →
    Q.rank = headRank S K →
    Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false →
    ActualRawCalibration S.entries (fixed S K) raw →
    ActualRawCalibration S.entries (fixed S K)
      (guardedHeadRules cv tv i L (guardedChildLeast W L) (K.map encodeTy) Q raw)

/-- Original Copy root, with no premise of target argument computability,
at the same installed head-rule guard that retains Mark and Lower. -/
def InstalledCopyReduct : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (W : List ProbeTy) (A : InstalledWindow S K W)
    (c : Nat) (P : StackPrograms) (Q : ConstructorPrograms)
    (slot : Program 3) (oldRaw : Program 5) (bf ef : Program 2) (τ : Ty),
    τ ∈ K →
    P.head = constructorHead →
    P.argument = constructorArgument A.scalar slot (K.map encodeTy) →
    Q.below = compareConstructors (dCore A.scalar A.path permutation) Q bf ef →
    A.raw = guardedHeadRules A.contextGuard A.typeGuard A.scalar A.least slot (K.map encodeTy) Q oldRaw →
    ∀ (α : Type) (Γ : List (Formula α)) (ctx ty q w r src dst payload : OTerm α),
      let x := addressTerm ctx ty src
      let y := addressTerm ctx ty dst
      D A.presentation c Γ (programGraph A.contextGuard (suc z) ![ctx]) →
      D A.presentation c Γ (programGraph A.typeGuard (suc z) ![ty]) →
      D A.presentation c Γ (programGraph A.raw (suc z) ![ctx,ty,q,w,r]) →
      D A.presentation c Γ (programGraph A.least (suc src) ![ctx,ty,q]) →
      D A.presentation c Γ (programGraph A.least (suc dst) ![ctx,ty,r]) →
      D A.presentation c Γ (bit rootTest ![q,w,r]) →
      D A.presentation c Γ (programGraph (frameSlot 0 1) payload ![q,w,r]) →
      D A.presentation c Γ (bit (guard 3 0) ![q,payload,r]) →
      D A.presentation c Γ (carrierOn A c y) →
      D A.presentation c Γ (typedOn A τ y) →
      D A.presentation c Γ (argumentsOn A P x) →
      D A.presentation c Γ (smallerOn A c P Q x) →
      D A.presentation c Γ (computableOn A τ y)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsInstalledCopyTargetsV1
