module

public import LogicLineages.NativeModule.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1
public import LogicLineages.PersistentMarking.NumberedWindowInternalDirectBoundaryGuardsTargets
public import LogicLineages.OrdinalComparison.TerminationOrdering.ID1Completion.SourceComputabilityCompletion.OriginalNumericListSortTargets

/-! Numeric list-map, sort, scalar guard and repack on the physical
constructor coordinate tapes. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericTargetsV1

open LogicLineages.ComputabilityKnowledge GorbowPRProgram List.Vector
open LogicLineages.OrdinalComparison.TerminationOrdering
open NumberedMultisetNumeric (numbersNumber)
open NumberedWindowFieldAlgorithm (pack)
open NumberedWindowInternalDirectBoundaryGuardsTargets (ScalarFit)
open NumberedWindowInternalFreshProbeParsedEmitter (rawContext)
open Paper16AccessibilityMilestoneConstructorCoordinatesBagsTargetsV1

def mappedSlots (L : Program 3) (types : List Nat) (ctx : Nat) (seeds : List Nat) : List Nat :=
  (seeds.map (fun q => evaluate (childAddress L types) (ctx ::ᵥ q ::ᵥ nil))).filter (· != 0)

def AddressSlotsOnSeeds : Prop :=
  ∀ (L : Program 3) (types seeds : List Nat) (ctx : Nat),
    evaluate (addressSlots L types) (numbersNumber seeds ::ᵥ ctx ::ᵥ nil) =
      numbersNumber (mappedSlots L types ctx seeds)

def ConstructorBagOnFields : Prop :=
  ∀ (i : Program 1) (test : Nat → Bool) (L : Program 3) (types : List Nat) (extras : Bool)
    (x ctx : Nat) (seeds : List Nat),
    ScalarFit i test →
    evaluate rawContext (x ::ᵥ nil) = ctx →
    evaluate (if extras then extraSlots else baseSlots) (x ::ᵥ nil) = pack seeds →
    (mappedSlots L types ctx seeds).all test = true →
    let addresses := (mappedSlots L types ctx seeds).insertionSort (· ≤ ·)
    evaluate (scratchBag i L types extras) (x ::ᵥ nil) = numbersNumber addresses ∧
      evaluate (coordinateBag i L types extras) (x ::ᵥ nil) = pack addresses

end LogicLineages.PersistentMarking.Paper16AccessibilityMilestoneConstructorCoordinatesScratchNumericTargetsV1
