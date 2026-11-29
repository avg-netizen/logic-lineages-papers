module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3
public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesSlotNumericTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.NumberedWindowArithmeticRawWitnessCode
public import LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumericDefinitions

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionTargetsV1

open LogicLineages.ComputabilityKnowledge.GorbowPRProgram (Program evaluate)
open LogicLineages.OrdinalComparison.TerminationOrdering.NumberedMultisetNumeric (numbersNumber)
open List.Vector
open NumberedWindowArithmeticLeastClass (finiteC)
open NumberedWindowArithmeticRawWitnessCode (encodeWitness)
open NumberedWindowArithmeticScalarTargets (fixed)
open NumberedWindowArithmeticTermCode (encodeTerm)
open NumberedWindowArithmeticTyCode (encodeTy)
open NumberedWindowConstructorArgumentAddresses (slot)
open NumberedWindowDomain (InWindow)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalDirectTypedListTargets (parsedPayload)
open NumberedWindowInternalSparsePathAdvanceTargets (ActualLeastCalibration)
open NumberedWindowInternalSparsePathEnvelope (field)
open NumberedWindowInternalSparseTypedRawTargets (ActualPackedWindow)
open NumberedWindowPrimitiveWitnessBits (ReplacementWitness)
open NumberedWindowSyntax (NTerm)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1 (addressSlots)
open Paper16AccessibilityMilestoneConstructorCoordinatesTypedLeastTargetsV1 (guardedChildLeast)
open Paper16AccessibilityMilestoneConstructorRuleRowsSelectTapeTargetsV3 (selectPayloadField)

/-- Read one of the three ordered original Stat witness lists from its
nested packed envelope. -/
def statPartField (side : Fin 3) : Program 5 :=
  .composition (field side.val) ![selectPayloadField 0]

def statPartScratch (G : Program 3) (types : List Nat) (side : Fin 3) : Program 5 :=
  .composition (addressSlots G types) ![.composition parsedPayload ![statPartField side], .projection 0]

def statPart (part : ReplacementWitness) : Fin 3 → List NTerm :=
  ![part.kept,part.removed,part.added]

def literalStatTape (Γ : List Ty) (τ : Ty) (q r : NTerm) (part : ReplacementWitness) : List.Vector Nat 5 :=
  (pack (Γ.map encodeTy)) ::ᵥ encodeTy τ ::ᵥ encodeTerm q ::ᵥ
    encodeWitness (.root (.stat part)) ::ᵥ encodeTerm r ::ᵥ nil

/-- Execute the same selected canonical slot mapper on the actual kept,
removed and inserted Stat terms in certificate order. -/
def StatPartitionEvaluation : Prop :=
  ∀ (S : Spine.Signature) (K Γ : List Ty) (W L : Program 3) (τ : Ty) (q r : NTerm)
    (partition : ReplacementWitness) (side : Fin 3),
    DecisionSourceUniverse.Closed K →
    ActualPackedWindow (fixed S K) W → ActualLeastCalibration (fixed S K) L →
    (∀ a ∈ statPart partition side, InWindow S K (finiteC Γ) a.type a) →
    ∃ codes, (statPart partition side).map (slot S K Γ) = codes.map some ∧
      evaluate (statPartScratch (guardedChildLeast W L) (K.map encodeTy) side)
        (literalStatTape Γ τ q r partition) = numbersNumber codes

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorRuleRowsStatPartitionTargetsV1
