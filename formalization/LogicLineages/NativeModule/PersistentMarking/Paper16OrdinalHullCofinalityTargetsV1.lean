module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullInitialTargetsV1

/-! Cofinality for the concrete finite-stage hull collapse. The hypothesis is
actual cofinality of the index sequence; the collapse is not identified with
the manuscript's N_B-critical collapse or with its cited BH endpoint. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullCofinalityTargetsV1

open Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullCollapseTargetsV1
open Paper16OrdinalHullOrderTargetsV1

def HullCofinalUnion : Prop :=
  ∀ (Λ : O) (a : Nat → O), Monotone a → (∀ n : Nat, a n ≤ Λ) →
    (∀ x : O, x < Λ → ∃ n : Nat, x < a n) →
    recursiveHull ω₁ Λ = ⋃ n : Nat, recursiveHull ω₁ (a n)

def HullCollapseCofinality : Prop :=
  ∀ (Λ : O) (a : Nat → O), Monotone a → (∀ n : Nat, a n ≤ Λ) →
    (∀ x : O, x < Λ → ∃ n : Nat, x < a n) →
    recursiveCollapse ω₁ Λ = ⨆ n : Nat, recursiveCollapse ω₁ (a n)

end LogicLineages.PersistentMarking.Paper16OrdinalHullCofinalityTargetsV1
