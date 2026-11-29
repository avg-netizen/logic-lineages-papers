module

public import Mathlib.SetTheory.Ordinal.Veblen

/-! Add the zero seed to a normal enumeration. This is the enumeration
needed for B_0's actual orbit from zero, as distinct from an orbit beginning
at the first positive enumerated value. No B_0 identity is assumed here. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalAugmentedEnumTargetsV1

open Ordinal

abbrev O := Ordinal.{0}

noncomputable def augmentedEnum (F : O → O) : O → O := enumOrd (insert 0 (Set.range F))

def AugmentedNormal : Prop := ∀ F : O → O, Order.IsNormal F → Order.IsNormal (augmentedEnum F)

def AugmentedZero : Prop := ∀ F : O → O, augmentedEnum F 0 = 0

def AugmentedBounds : Prop := ∀ F : O → O, Order.IsNormal F →
  ∀ a : O, augmentedEnum F a ≤ F a ∧ F a ≤ augmentedEnum F (a + 1)

def AugmentedLimit : Prop := ∀ F : O → O, Order.IsNormal F →
  ∀ a : O, Order.IsSuccLimit a → augmentedEnum F a = F a

def AugmentedPositiveFixed : Prop := ∀ F : O → O, Order.IsNormal F →
  (∀ a : O, Order.IsSuccLimit (F a)) →
  ∀ a : O, a ≠ 0 → (augmentedEnum F a = a ↔ F a = a)

end LogicLineages.PersistentMarking.Paper16OrdinalAugmentedEnumTargetsV1
