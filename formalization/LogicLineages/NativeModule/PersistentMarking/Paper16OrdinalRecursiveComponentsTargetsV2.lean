module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportMinimalTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalSourcesTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullOrderTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalTargetsV1

/-! Cantorian component closure and exact generator sources for the actual
recursive hull at omega-one. No identification with N_B or norm bound. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalRecursiveComponentsTargetsV2

open Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullCollapseTargetsV1
open Paper16OrdinalHullOrderTargetsV1 Paper16OrdinalNormalSupportTargetsV1

abbrev O := Paper16OrdinalHullTargetsV1.O

def RecursiveHullComponents : Prop :=
  ∀ a x : O, x ∈ recursiveHull ω₁ a ↔
    ∀ g ∈ normalSupport x, g ∈ recursiveHull ω₁ a

def RecursiveHullComponentSources : Prop :=
  ∀ a x : O, x ∈ recursiveHull ω₁ a ↔
    ∀ g ∈ normalSupport x, g = ω₁ ∨
      ∃ b : O, b ∈ recursiveHull ω₁ a ∧ b < a ∧ recursiveCollapse ω₁ b = g

end LogicLineages.PersistentMarking.Paper16OrdinalRecursiveComponentsTargetsV2
