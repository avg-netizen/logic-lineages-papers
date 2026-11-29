module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryInversionTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryDualTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryReductionTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryDerivationTargetsV1

/-- Disjunctive principal cut reduction. The two premiss proofs already use
strictly smaller cut ranks; the principal cut formula may have rank rho. -/
def DisjunctiveReduction : Prop :=
  ∀ (B : Positive (Fin 1)) (rho : Ordinal.{0}) (p : InfFormula),
    conjunctive p = false → rank p ≤ rho →
    ∀ (alpha beta : Ordinal.{0}) (Gamma : Set InfFormula),
      InfDerivation B rho alpha (insert p Gamma) →
      InfDerivation B rho beta (insert (dual p) Gamma) →
      InfDerivation B rho (beta + alpha) Gamma

def CutReduction : Prop :=
  ∀ (B : Positive (Fin 1)) (rho : Ordinal.{0}) (p : InfFormula), rank p ≤ rho →
    ∀ (alpha beta : Ordinal.{0}) (Gamma : Set InfFormula),
      InfDerivation B rho alpha (insert p Gamma) →
      InfDerivation B rho beta (insert (dual p) Gamma) →
      InfDerivation B rho (max (alpha + beta) (beta + alpha)) Gamma

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryReductionTargetsV1
