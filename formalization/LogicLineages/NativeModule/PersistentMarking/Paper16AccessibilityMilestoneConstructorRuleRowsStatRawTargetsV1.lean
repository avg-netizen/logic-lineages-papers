module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatSourceTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardTargetsV1

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1

open FirstOrder Language LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus ID1Completion.InternalControlGraph
open ID1Completion.InternalAcceptance (branch conjunction)
open ID1Completion.InternalGraphComposition (OTerm)
open ID1Completion.InternalTagArithmeticSyntaxProof (suc z)
open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open List.Vector
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticAllContextBits (addressRSBit)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalDirectCoreNumericTargets (PositiveFit CountFit)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalFreshProbeDispatchProgram (literal)
open NumberedWindowInternalSparseAddressPositiveCalibrationTargets (ActualContextGuard ActualTypeGuard)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration ActualRawCalibration packedRaw)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowScalarAlgorithm (scalar vertices)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesTargetsV1 (headRank)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorInductionTargetsV2 (ConstructorPrograms)
open Paper16AccessibilityMilestoneConstructorRuleRowsCanonicalLabelTargetsV2 (rawRootAt atCanonicalEndpoints)
open Paper16AccessibilityMilestoneConstructorRuleRowsContextReductTargetsV2 (canonicalBaseStep)
open Paper16AccessibilityMilestoneConstructorRuleRowsGuardedForwardTargetsV1 (RawGuardBranch)
open Paper16AccessibilityMilestoneConstructorRuleRowsScopedLabelTargetsV1 (scopedLabelTest)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatWitnessFuelTargetsV1 (statPairFuel)

def statRaw (cv tv : Program 1) (test raw : Program 5) : Program 5 :=
  branch (scopedLabelTest cv tv) raw
    (conjunction raw (branch (rawRootAt 4 1) (literal 5 1) test))

def compiledStat (S : Spine.Signature) (K : List Ty) (C : Program 3) (i : Program 1)
    (W L childPath : Program 3) (count : Program 2) (Q : ConstructorPrograms) : Program 5 :=
  atCanonicalEndpoints L (canonicalBaseStep (dCore i childPath count) i
    (guardedChildLeast W L) (K.map encodeTy) Q (statPairFuel C (fixed S K) K))

def StatRawOpen : Prop :=
  ∀ (cv tv : Program 1) (test raw : Program 5) (B : Positive (Fin 1))
    (α : Type) (Γ : List (Formula α)) (xs : Fin 5 → OTerm α),
    (Nonempty (Derivation B Γ (programGraph (statRaw cv tv test raw) (suc z) xs)) →
      Nonempty (Derivation B Γ (programGraph raw (suc z) xs)) ∧
      (Nonempty (Derivation B Γ (programGraph (scopedLabelTest cv tv) (suc z) xs)) →
        Nonempty (Derivation B Γ (programGraph (rawRootAt 4 1) (suc z) xs)) →
        Nonempty (Derivation B Γ (programGraph test (suc z) xs)))) ∧
    (Nonempty (Derivation B Γ (programGraph raw (suc z) xs)) →
      RawGuardBranch B Γ (rawRootAt 4 1) test xs →
      Nonempty (Derivation B Γ (programGraph (statRaw cv tv test raw) (suc z) xs)))

/-- Calibrate the Stat raw wrapper with the independently installed
child-path program. The caller retains the child path to transport
its actual Mark/Lower reports into a successor instance. -/
def StatRawCalibration : Prop :=
  ∀ (S : Spine.Signature) (K : List Ty) (cv tv i : Program 1) (C W L childPath : Program 3)
    (count : Program 2) (Q : ConstructorPrograms) (raw : Program 5),
    let s := fixed S K
    DecisionSourceUniverse.Closed K → ActualContextGuard cv → ActualTypeGuard tv →
    ScalarFit i (scalar s) → ActualPackedWindow s W → ActualLeastCalibration s L →
    PositiveFit childPath (addressRSBit S K) → CountFit count →
    (∀ n, evaluate (scratchVertices C s) (n ::ᵥ nil) = numbersNumber (vertices s n)) →
    Q.rank = headRank S K → Q.base = coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false →
    ActualRawCalibration S.entries s raw →
    ActualRawCalibration S.entries s (statRaw cv tv (compiledStat S K C i W L childPath count Q) raw)

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatRawTargetsV1
