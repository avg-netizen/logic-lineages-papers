module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledDerivationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledAbsorptionTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1

def ControlledAbsorption : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator), SkolemLaws H →
    ∀ (X : Set Ordinal.{0}) (rho alpha : Ordinal.{0}) (Gamma : Set InfFormula),
      ControlledDerivation B (extend H X) rho alpha Gamma →
      X ⊆ H (sequentParameters Gamma) → ControlledDerivation B H rho alpha Gamma

end LogicLineages.PersistentMarking.Paper16ID1ControlledAbsorptionTargetsV1
