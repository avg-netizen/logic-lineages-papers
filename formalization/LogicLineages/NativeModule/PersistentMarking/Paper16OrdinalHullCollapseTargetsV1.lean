module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullMissingTargetsV1

/-! Well-founded recursion using the least ordinal omitted from the concrete
finite-stage hull. The recursive equation is an independent ordinal-analysis
supplier; no identification with the manuscript's norm-controlled collapse is
asserted here. -/

@[expose] public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullCollapseTargetsV1

open Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullMissingTargetsV1

noncomputable def recursiveCollapse (Omega : O) : O → O :=
  (wellFounded_lt (α := O)).fix fun a previous => leastMissing (hull Omega a previous)

def RecursiveCollapseEquation : Prop :=
  ∀ Omega a : O, recursiveCollapse Omega a =
    leastMissing (hull Omega a (fun b _ => recursiveCollapse Omega b))

def RecursiveCollapseLaws : Prop :=
  ∀ Omega a : O,
    0 < recursiveCollapse Omega a ∧ recursiveCollapse Omega a < ω₁ ∧
    recursiveCollapse Omega a ∉ hull Omega a (fun b _ => recursiveCollapse Omega b) ∧
      ∀ θ : O, θ < recursiveCollapse Omega a →
        θ ∈ hull Omega a (fun b _ => recursiveCollapse Omega b)

def RecursiveCollapseUniqueness : Prop :=
  ∀ (Omega : O) (f : O → O),
    (∀ a : O, f a = leastMissing (hull Omega a (fun b _ => f b))) →
      f = recursiveCollapse Omega

end LogicLineages.PersistentMarking.Paper16OrdinalHullCollapseTargetsV1
