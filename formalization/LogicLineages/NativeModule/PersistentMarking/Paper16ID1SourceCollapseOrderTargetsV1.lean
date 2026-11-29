module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedSoundnessTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1SourceCollapseOrderTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16PohlersHullTargetsV1 Paper16PohlersOperatorTargetsV1
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open scoped Ordinal

def SourceCollapseCountable : Prop := ∀ a : Ordinal.{0}, sourceCollapse (Ordinal.omega 1) a < Ordinal.omega 1

def SourceCollapseMonotone : Prop := Monotone (sourceCollapse (Ordinal.omega 1))

def SourceCollapseRestrictedStrict : Prop :=
  ∀ (a b : Ordinal.{0}), b < a → b ∈ sourceOperator (Ordinal.omega 1) a ∅ →
    sourceCollapse (Ordinal.omega 1) b < sourceCollapse (Ordinal.omega 1) a

def SourceCollapseBelowBH : Prop :=
  ∀ a : Ordinal.{0}, a < Ordinal.epsilon (Ordinal.omega 1 + 1) →
    a ∈ sourceOperator (Ordinal.omega 1) (Ordinal.epsilon (Ordinal.omega 1 + 1)) ∅ →
      sourceCollapse (Ordinal.omega 1) a < bachmannHoward

def SourceStageBelowBH : Prop :=
  ∀ (B : Positive (Fin 1)) (a alpha : Ordinal.{0}) (n : Nat),
    a < Ordinal.epsilon (Ordinal.omega 1 + 1) →
    a ∈ sourceOperator (Ordinal.omega 1) (Ordinal.epsilon (Ordinal.omega 1 + 1)) ∅ →
    ControlledDerivation B (sourceOperator (Ordinal.omega 1) a) (Ordinal.omega 1) alpha
      {InfFormula.member (Ordinal.omega 1) n true} → belowStage B bachmannHoward n

end LogicLineages.PersistentMarking.Paper16ID1SourceCollapseOrderTargetsV1
