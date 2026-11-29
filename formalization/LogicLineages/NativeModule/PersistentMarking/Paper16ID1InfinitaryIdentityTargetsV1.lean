module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDerivationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDualTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryIdentityTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDerivationTargetsV1

/-- Cut-free identity is constructed from the logical rules, rather than
introduced as an arbitrary compound-formula axiom. -/
def BoundedIdentity : Prop := ∀ (B : Positive (Fin 1)) (p : InfFormula),
  InfDerivation B 0 (2 * rank p) {p, dual p}

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryIdentityTargetsV1
