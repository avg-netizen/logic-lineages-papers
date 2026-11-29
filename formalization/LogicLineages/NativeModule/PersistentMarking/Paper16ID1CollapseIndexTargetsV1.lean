module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SourceCollapseOrderTargetsV1
public import Mathlib.SetTheory.Ordinal.Principal

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1CollapseIndexTargetsV1

open Paper16PohlersOperatorTargetsV1 Paper16PohlersHullTargetsV1
open scoped Ordinal

noncomputable def collapseIndex (g b : Ordinal.{0}) : Ordinal.{0} := g + ω ^ b

noncomputable def extendedIndex (g b : Ordinal.{0}) : Ordinal.{0} := collapseIndex g b + 1

def CollapseIndexStep : Prop := ∀ g b c : Ordinal.{0}, c < b →
  collapseIndex g c < collapseIndex g b ∧ collapseIndex (extendedIndex g c) c < collapseIndex g b

def ExtendedIndexControl : Prop := ∀ g b : Ordinal.{0},
  g ∈ sourceOperator (Ordinal.omega 1) g ∅ → b ∈ sourceOperator (Ordinal.omega 1) g ∅ →
    extendedIndex g b ∈ sourceOperator (Ordinal.omega 1) (extendedIndex g b) ∅ ∧
    sourceCollapse (Ordinal.omega 1) (collapseIndex g b) ∈
      sourceOperator (Ordinal.omega 1) (extendedIndex g b) ∅

end LogicLineages.PersistentMarking.Paper16ID1CollapseIndexTargetsV1
