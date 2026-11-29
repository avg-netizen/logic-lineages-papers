module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledArithmeticTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledInversionTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledReductionTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1

def ControlledDisjunctiveReduction : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator), SkolemLaws H → ArithmeticHullLaws H →
    ∀ (rho : Ordinal.{0}) (p : InfFormula), conjunctive p = false → rank p ≤ rho →
      ∀ (alpha beta : Ordinal.{0}) (Gamma : Set InfFormula),
        parameters p ⊆ H (sequentParameters Gamma) →
        ControlledDerivation B H rho alpha (insert p Gamma) →
        ControlledDerivation B H rho beta (insert (dual p) Gamma) →
        ControlledDerivation B H rho (beta + alpha) Gamma

def ControlledCutReduction : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator), SkolemLaws H → ArithmeticHullLaws H →
    ∀ (rho : Ordinal.{0}) (p : InfFormula), rank p ≤ rho →
      ∀ (alpha beta : Ordinal.{0}) (Gamma : Set InfFormula),
        parameters p ⊆ H (sequentParameters Gamma) →
        ControlledDerivation B H rho alpha (insert p Gamma) →
        ControlledDerivation B H rho beta (insert (dual p) Gamma) →
        ControlledDerivation B H rho (max (alpha + beta) (beta + alpha)) Gamma

end LogicLineages.PersistentMarking.Paper16ID1ControlledReductionTargetsV1
