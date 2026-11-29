module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullTargetsV1

/-! Critical-generator extraction for the actual finite-stage hull. This is a
prerequisite of the Cantorian component comparison in Pohlers 9.3.5--9.3.6.
It does not identify canonical SC supports, N_B, the collapse endpoint or ID1 norms. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullCriticalSourcesTargetsV1

open Ordinal Paper16OrdinalHullTargetsV1

def StrongCriticalAdditionFactors : Prop :=
  ∀ (g : O), g ∈ Set.range gamma → ∀ (x y : O),
    x + y = g → x = g ∨ y = g

def StrongCriticalVeblenFactors : Prop :=
  ∀ (g : O), g ∈ Set.range gamma → ∀ (x y : O),
    veblen x y = g → x = g ∨ y = g

def HullStrongCriticalSources : Prop :=
  ∀ (Omega a : O) (previous : ∀ b : O, b < a → O) (g : O),
    g ∈ Set.range gamma →
    (g ∈ hull Omega a previous ↔
      g = Omega ∨ ∃ b : O, b ∈ hull Omega a previous ∧
        ∃ h : b < a, previous b h = g)

end LogicLineages.PersistentMarking.Paper16OrdinalHullCriticalSourcesTargetsV1
