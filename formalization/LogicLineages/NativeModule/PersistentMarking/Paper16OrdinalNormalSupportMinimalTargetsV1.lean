module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportAdditionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportVeblenTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullTargetsV1

/-! Minimal critical generating support and Cantorian closure of the actual
hull when its generators are strongly critical. This does not identify Omega,
N_B, the manuscript collapse endpoint, or the ID1 norm theorem. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportMinimalTargetsV1

open Ordinal
open Paper16OrdinalNormalSupportTargetsV1

def Generates (C : Finset O) (a : O) : Prop :=
  ∀ H : Set O, 0 ∈ H →
    (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) →
    (∀ x ∈ H, ∀ y ∈ H, veblen x y ∈ H) →
    (∀ g ∈ C, g ∈ H) → a ∈ H

def NormalSupportMinimality : Prop :=
  ∀ (a : O) (C : Finset O), (∀ g ∈ C, g ∈ Set.range gamma) →
    (Generates C a ↔ normalSupport a ⊆ C)

def HullNormalSupport : Prop :=
  ∀ (Omega a : O) (previous : ∀ b : O, b < a → O),
    Omega ∈ Set.range gamma → (∀ b h, previous b h ∈ Set.range gamma) →
    ∀ x : O, x ∈ Paper16OrdinalHullTargetsV1.hull Omega a previous ↔
      ∀ g ∈ normalSupport x, g ∈ Paper16OrdinalHullTargetsV1.hull Omega a previous

end LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportMinimalTargetsV1
