module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportMinimalTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseTargetsV1

/-! Independent empty-seed instance of Pohlers9.3.5/9.4.1. Canonical SC is
the named normalSupport whose published recurrences and uniqueness are
proved separately. The source hull is the intersection of all Cantorian
sets with zero/Omega and restricted earlier source-collapse closure. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16PohlersHullTargetsV1

open Ordinal
open Paper16OrdinalNormalSupportTargetsV1 Paper16OrdinalHullMissingTargetsV1

def Cantorian (H : Set Ordinal.{0}) : Prop :=
  ∀ a : Ordinal.{0}, a ∈ H ↔ ∀ g ∈ normalSupport a, g ∈ H

def sourceClosed (Omega a : Ordinal.{0})
    (previous : ∀ b : Ordinal.{0}, b < a → Ordinal.{0}) (H : Set Ordinal.{0}) : Prop :=
  0 ∈ H ∧ Omega ∈ H ∧ Cantorian H ∧ ∀ b ∈ H, ∀ h : b < a, previous b h ∈ H

def sourceHull (Omega a : Ordinal.{0})
    (previous : ∀ b : Ordinal.{0}, b < a → Ordinal.{0}) : Set Ordinal.{0} :=
  {x | ∀ H : Set Ordinal.{0}, sourceClosed Omega a previous H → x ∈ H}

noncomputable def sourceCollapse (Omega : Ordinal.{0}) : Ordinal.{0} → Ordinal.{0} :=
  (wellFounded_lt (α := Ordinal.{0})).fix fun a previous => leastMissing (sourceHull Omega a previous)

noncomputable def bachmannHoward : Ordinal.{0} :=
  sourceCollapse (Ordinal.omega 1) (epsilon (Ordinal.omega 1 + 1))

def SourceHullMatches : Prop :=
  ∀ (Omega a : Ordinal.{0}) (previous : ∀ b : Ordinal.{0}, b < a → Ordinal.{0}),
    Omega ∈ Set.range gamma → (∀ b h, previous b h ∈ Set.range gamma) →
    sourceHull Omega a previous = Paper16OrdinalHullTargetsV1.hull Omega a previous

def SourceCollapseEquation : Prop :=
  ∀ Omega a : Ordinal.{0}, sourceCollapse Omega a =
    leastMissing (sourceHull Omega a (fun b _ => sourceCollapse Omega b))

def SourceCollapseMatches : Prop :=
  ∀ Omega : Ordinal.{0}, Omega ∈ Set.range gamma → ∀ a : Ordinal.{0},
    sourceCollapse Omega a = Paper16OrdinalHullCollapseTargetsV1.recursiveCollapse Omega a

end LogicLineages.PersistentMarking.Paper16PohlersHullTargetsV1
