module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatCapTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectCoreNumericTargets

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering
open List.Vector
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowArithmeticAllContextBits (addressRSBit)
open NumberedWindowArithmeticDirectCode (encodeDirectWitness)
open NumberedWindowArithmeticDirectMultisetBits (DirectMultisetWitness)
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowDomain (InWindow)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalDirectCoreTargets (dCore)
open NumberedWindowInternalDirectCoreNumericTargets (PositiveFit CountFit)
open NumberedWindowInternalSparseCoverScratch (scratchVertices)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparsePathEnvelope (run)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowPrimary (Primary)
open NumberedWindowPrimitiveWitnessBits (ReplacementWitness)
open NumberedWindowPrimitiveWitnessTargets (SuppliedReplacementMatrix)
open NumberedWindowScalarAlgorithm (scalar vertices)
open NumberedWindowSyntax (NTerm NArgs)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (coordinateBag)
open Paper16AccessibilityMilestoneConstructorCoordinatesProfileTargetsV1 (sourceAddress)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsStatInsertionTargetsV1 (statInsertion)

def statDirectWitness (S : Spine.Signature) (K Γ : List Ty) (part : ReplacementWitness) :
    Option DirectMultisetWitness := do
  let keep ← part.kept.mapM (slot S K Γ)
  let rem ← part.removed.mapM (slot S K Γ)
  let ins ← part.added.mapM (statInsertion S K Γ part.removed)
  pure ⟨keep,rem,ins⟩

def StatDirectAcceptance : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (C : Program 3) (i : Program 1) (W L path : Program 3)
    (count : Program 2) (f g : Head) (k : Nat) (bs es out : NArgs) (x y : NTerm) (part : ReplacementWitness),
    let s := fixed S K
    let source := NTerm.numbered f g.result (k+1) bs es
    let target := NTerm.ordinary g out
    let bag := coordinateBag i (guardedChildLeast W L) (K.map encodeTy) false
    DecisionSourceUniverse.Closed K →
    ScalarFit i (scalar s) → PositiveFit path (addressRSBit S K) → CountFit count →
    ActualPackedWindow s W → ActualLeastCalibration s L →
    (∀ n, evaluate (scratchVertices C s) (n ::ᵥ nil) = numbersNumber (vertices s n)) →
    InWindow S K (finiteC Γ) g.result source → InWindow S K (finiteC Γ) g.result target →
    InWindow S K (finiteC Γ) g.result x → InWindow S K (finiteC Γ) g.result y →
    Primary S K (finiteC Γ) g.result source x → Primary S K (finiteC Γ) g.result target y →
    SuppliedReplacementMatrix bs out part →
    ∃ w, statDirectWitness S K Γ part = some w ∧
      evaluate (dCore i path count) (run bag (sourceAddress Γ g.result x) ::ᵥ
        encodeDirectWitness w ::ᵥ run bag (sourceAddress Γ g.result y) ::ᵥ nil) = 1

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatDirectTargetsV1
