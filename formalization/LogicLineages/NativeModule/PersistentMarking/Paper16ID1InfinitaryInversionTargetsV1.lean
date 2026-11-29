module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDerivationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryInversionTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDerivationTargetsV1

def ConjunctiveInversion : Prop :=
  ∀ (B : Positive (Fin 1)) (rho : Ordinal.{0}) (p : InfFormula), conjunctive p = true →
    ∀ (i : Index p) (alpha : Ordinal.{0}) (Gamma : Set InfFormula),
      InfDerivation B rho alpha Gamma →
      InfDerivation B rho alpha (insert (child B p i) (Gamma \ {p}))

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryInversionTargetsV1
