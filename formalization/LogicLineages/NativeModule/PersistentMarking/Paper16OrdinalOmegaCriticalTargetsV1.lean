module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullMissingTargetsV1

/-! Actual strongly critical ordinals cofinal below omega-one and criticality
of omega-one itself. No manuscript N_B identification or norm bound is assumed. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalOmegaCriticalTargetsV1

open Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullMissingTargetsV1

def seedStage (S : Set O) : Nat → Set O
  | 0 => insert 0 S
  | n + 1 => seedStage S n ∪
      (Set.image2 (· + ·) (seedStage S n) (seedStage S n) ∪
        Set.image2 Ordinal.veblen (seedStage S n) (seedStage S n))

def seedClosure (S : Set O) : Set O := ⋃ n : Nat, seedStage S n

def CountableOrdinalPrefix : Prop :=
  ∀ b : O, b < ω₁ → (Set.Iio b).Countable

def CriticalClosureMissing : Prop :=
  ∀ H : Set O, H.Countable → 0 ∈ H →
    (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) →
    (∀ x ∈ H, ∀ y ∈ H, veblen x y ∈ H) →
    leastMissing H ∈ Set.range gamma

def CountableCriticalCofinality : Prop :=
  ∀ b : O, b < ω₁ → ∃ g : O, b < g ∧ g < ω₁ ∧ g ∈ Set.range gamma

def OmegaOneStrongCritical : Prop := (ω₁ : O) ∈ Set.range gamma

end LogicLineages.PersistentMarking.Paper16OrdinalOmegaCriticalTargetsV1
