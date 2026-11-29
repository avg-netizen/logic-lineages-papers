module

public import Mathlib.SetTheory.Ordinal.Veblen
public import Mathlib.SetTheory.Ordinal.CantorNormalForm
public import Mathlib.Data.Finset.Union

/-! Finite strongly-critical support, a prerequisite of the Cantorian hull
comparison in Pohlers 9.3.5--9.3.6. This asserts a finite generating support,
not uniqueness of the canonical SC normal form, the manuscript collapse
identification, or a proof-theoretic norm theorem. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalStrongCriticalSupportTargetsV1

open Ordinal

def FiniteStrongCriticalSupport : Prop :=
  ∀ a : Ordinal.{0}, ∃ C : Finset Ordinal.{0},
    (∀ g ∈ C, g ∈ Set.range gamma ∧ g ≤ a) ∧
    ∀ H : Set Ordinal.{0}, 0 ∈ H →
      (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) →
      (∀ x ∈ H, ∀ y ∈ H, veblen x y ∈ H) →
      (∀ g ∈ C, g ∈ H) → a ∈ H

end LogicLineages.PersistentMarking.Paper16OrdinalStrongCriticalSupportTargetsV1
