module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledReductionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PartialCutEliminationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledCutEliminationTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1PartialCutEliminationTargetsV1
open scoped Ordinal

def ControlledSingleCutElimination : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator), SkolemLaws H → ArithmeticHullLaws H →
    ∀ (rho alpha : Ordinal.{0}) (Gamma : Set InfFormula),
      ControlledDerivation B H (rho + 1) alpha Gamma → ControlledDerivation B H rho (ω ^ alpha) Gamma

def ControlledFiniteCutElimination : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator), SkolemLaws H → ArithmeticHullLaws H →
    ∀ (rho : Ordinal.{0}) (n : Nat) (alpha : Ordinal.{0}) (Gamma : Set InfFormula),
      ControlledDerivation B H (rho + (n : Ordinal.{0})) alpha Gamma →
        ControlledDerivation B H rho (exponentialHeight alpha n) Gamma

def SourceFiniteCutElimination : Prop :=
  ∀ (Omega a : Ordinal.{0}) (B : Positive (Fin 1)) (rho : Ordinal.{0})
    (n : Nat) (alpha : Ordinal.{0}) (Gamma : Set InfFormula),
      ControlledDerivation B (Paper16PohlersOperatorTargetsV1.sourceOperator Omega a)
        (rho + (n : Ordinal.{0})) alpha Gamma →
      ControlledDerivation B (Paper16PohlersOperatorTargetsV1.sourceOperator Omega a)
        rho (exponentialHeight alpha n) Gamma

end LogicLineages.PersistentMarking.Paper16ID1ControlledCutEliminationTargetsV1
