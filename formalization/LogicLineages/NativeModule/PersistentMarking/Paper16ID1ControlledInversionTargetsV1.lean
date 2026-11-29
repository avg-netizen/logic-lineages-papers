module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledDerivationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledInversionTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1ControlledDerivationTargetsV1

def ControlledInversion : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator), SkolemLaws H →
    ∀ (rho : Ordinal.{0}) (p : InfFormula), conjunctive p = true →
      ∀ (i : Index p) (alpha : Ordinal.{0}) (Gamma : Set InfFormula),
        ControlledDerivation B H rho alpha Gamma →
        ControlledDerivation B (extend H (parameters p)) rho alpha (insert (child B p i) (Gamma \ {p}))

end LogicLineages.PersistentMarking.Paper16ID1ControlledInversionTargetsV1
