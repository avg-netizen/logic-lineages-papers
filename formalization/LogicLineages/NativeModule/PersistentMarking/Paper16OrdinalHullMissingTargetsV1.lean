module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullTargetsV1
public import Mathlib.SetTheory.Cardinal.Regular

/-! Frozen least-missing supplier for the concrete countable hull. These laws
do not identify the hull with the manuscript's strongly-critical-component
closure and do not assert the ID1 norm theorem. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullMissingTargetsV1

open Ordinal
open Paper16OrdinalHullTargetsV1

def CountableOmission : Prop :=
  ∀ H : Set O, H.Countable → ∃ θ : O, θ < ω₁ ∧ θ ∉ H

noncomputable def leastMissing (H : Set O) : O := sInf {θ | θ ∉ H}

def LeastMissingLaws : Prop :=
  ∀ H : Set O, H.Countable →
    leastMissing H < ω₁ ∧ leastMissing H ∉ H ∧
      ∀ θ : O, θ < leastMissing H → θ ∈ H

def HullMissingLaws : Prop :=
  ∀ (Omega a : O) (previous : ∀ b : O, b < a → O),
    leastMissing (hull Omega a previous) < ω₁ ∧
      leastMissing (hull Omega a previous) ∉ hull Omega a previous ∧
      ∀ θ : O, θ < leastMissing (hull Omega a previous) → θ ∈ hull Omega a previous

end LogicLineages.PersistentMarking.Paper16OrdinalHullMissingTargetsV1
