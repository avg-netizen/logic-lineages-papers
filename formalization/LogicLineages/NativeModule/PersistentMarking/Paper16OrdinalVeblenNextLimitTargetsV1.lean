module

public import Mathlib.SetTheory.Ordinal.Veblen
public import LogicLineages.PersistentMarking.OrdinalNativeIterationTargets

/-! The exact countable pointwise-limit law needed for the native
function-space B_0 orbit. This supplies no higher-type calibration premise. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalVeblenNextLimitTargetsV1

open OrdinalRealizationTargets OrdinalNativeIterationTargets

def VeblenRangeIndexSubset : Prop :=
  ∀ i j : Ordinal.{0}, i ≤ j → Set.range (Ordinal.veblen j) ⊆ Set.range (Ordinal.veblen i)

def CountableVeblenNextLimit : Prop :=
  ∀ lim : CountableOrdinal, Order.IsSuccLimit lim.val →
    ∀ (z : Ordinal.{0}) (f : EarlierStages lim → Ordinal.{0}),
      (∀ b : EarlierStages lim,
        IsLeast {g : Ordinal.{0} | z < g ∧ g ∈ Set.range (Ordinal.veblen (1 + b.val))} (f b)) →
      IsLeast {g : Ordinal.{0} | z < g ∧ g ∈ Set.range (Ordinal.veblen lim.val)} (⨆ b, f b)

end LogicLineages.PersistentMarking.Paper16OrdinalVeblenNextLimitTargetsV1
