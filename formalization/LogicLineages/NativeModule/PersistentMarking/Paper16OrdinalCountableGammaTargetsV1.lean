module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalTargetsV1

/-! Exact countable part of the ordinary strongly critical enumeration. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalCountableGammaTargetsV1

open Ordinal Paper16OrdinalHullTargetsV1

def CountableGamma : Prop := ∀ a : O, a < ω₁ → gamma a < ω₁

def CountableVeblenDiagonal : Prop := ∀ a : O, a < ω₁ → veblen a 0 < ω₁

def CountableCriticalEnumeration : Prop :=
  Set.range gamma ∩ Set.Iio (ω₁ : O) = gamma '' Set.Iio (ω₁ : O)

end LogicLineages.PersistentMarking.Paper16OrdinalCountableGammaTargetsV1
