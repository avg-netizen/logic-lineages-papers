module

public import Mathlib.SetTheory.Ordinal.Veblen
public import Mathlib.Data.Set.Countable
public import Mathlib.Order.Monotone.Basic

/-! Frozen first supplier for the independent ordinal-analysis hull. These are
the finite closure stages under addition, the ordinary Veblen operation and
an earlier collapse-value function, starting from zero and Omega. No equality
with the manuscript's norm-controlled collapse, no strongly-critical-component
equivalence, and no ID1 norm theorem is asserted in this module. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullTargetsV1

abbrev O := Ordinal.{0}

noncomputable def earlierValue (a : O) (previous : ∀ b : O, b < a → O) (b : O) : O :=
  if h : b < a then previous b h else 0

def hullStep (a : O) (previous : ∀ b : O, b < a → O) (S : Set O) : Set O :=
  S ∪ (Set.image2 (· + ·) S S ∪ (Set.image2 Ordinal.veblen S S ∪ earlierValue a previous '' S))

noncomputable def hullStage (Omega a : O) (previous : ∀ b : O, b < a → O) : Nat → Set O
  | 0 => {0, Omega}
  | n + 1 => hullStep a previous (hullStage Omega a previous n)

noncomputable def hull (Omega a : O) (previous : ∀ b : O, b < a → O) : Set O :=
  ⋃ n : Nat, hullStage Omega a previous n

def HullClosed (Omega a : O) (previous : ∀ b : O, b < a → O) (H : Set O) : Prop :=
  0 ∈ H ∧ Omega ∈ H ∧
    (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) ∧
    (∀ x ∈ H, ∀ y ∈ H, Ordinal.veblen x y ∈ H) ∧
    (∀ x ∈ H, ∀ h : x < a, previous x h ∈ H)

def HullClosure : Prop :=
  ∀ (Omega a : O) (previous : ∀ b : O, b < a → O),
    HullClosed Omega a previous (hull Omega a previous)

def HullMinimality : Prop :=
  ∀ (Omega a : O) (previous : ∀ b : O, b < a → O) (H : Set O),
    HullClosed Omega a previous H → hull Omega a previous ⊆ H

def HullCountability : Prop :=
  ∀ (Omega a : O) (previous : ∀ b : O, b < a → O), (hull Omega a previous).Countable

end LogicLineages.PersistentMarking.Paper16OrdinalHullTargetsV1
