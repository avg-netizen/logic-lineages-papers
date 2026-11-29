module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryReductionTargetsV1
public import Mathlib.SetTheory.Ordinal.Principal

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1PartialCutEliminationTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDerivationTargetsV1
open scoped Ordinal

noncomputable def exponentialHeight (a : Ordinal.{0}) : Nat → Ordinal.{0}
  | 0 => a
  | n + 1 => ω ^ exponentialHeight a n

def SingleCutElimination : Prop :=
  ∀ (B : Positive (Fin 1)) (rho alpha : Ordinal.{0}) (Gamma : Set InfFormula),
    InfDerivation B (rho + 1) alpha Gamma → InfDerivation B rho (ω ^ alpha) Gamma

def FiniteCutElimination : Prop :=
  ∀ (B : Positive (Fin 1)) (rho : Ordinal.{0}) (n : Nat) (alpha : Ordinal.{0}) (Gamma : Set InfFormula),
    InfDerivation B (rho + (n : Ordinal.{0})) alpha Gamma →
      InfDerivation B rho (exponentialHeight alpha n) Gamma

end LogicLineages.PersistentMarking.Paper16ID1PartialCutEliminationTargetsV1
