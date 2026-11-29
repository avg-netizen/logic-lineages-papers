module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PartialCutEliminationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersBHTargetsV2

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1ProofHeightBoundTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1TautologyHeightTargetsV1 Paper16ID1PartialCutEliminationTargetsV1

def TautologyBelowEpsilon : Prop :=
  ∀ (xi a : Ordinal.{0}), a < Ordinal.epsilon xi →
    ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n), tautologyHeight a phi < Ordinal.epsilon xi

def CutHeightsBelowEpsilon : Prop :=
  ∀ (xi a : Ordinal.{0}), a < Ordinal.epsilon xi →
    ∀ n : Nat, exponentialHeight a n < Ordinal.epsilon xi

def TranslationHeightsBelowEndpoint : Prop :=
  ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n) (k : Nat),
    exponentialHeight (tautologyHeight (Ordinal.omega 1) phi) k < ActualOmegaTower.endpoint

end LogicLineages.PersistentMarking.Paper16ID1ProofHeightBoundTargetsV1
