module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveEvaluationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveMonotonicityTargetsV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1PositiveEvaluationTargetsV1

def ControlledPositiveMonotonicity : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator), SkolemLaws H → ArithmeticHullLaws H →
    ∀ (rho eta : Ordinal.{0}) (Gamma : Set InfFormula) (P Q : Nat → InfFormula),
      eta ∈ H ∅ → (∀ n, parameters (P n) ⊆ H ∅) → (∀ n, parameters (Q n) ⊆ H ∅) →
      (∀ n, ControlledDerivation B H rho eta (insert (dual (P n)) (insert (Q n) Gamma))) →
      ∀ (α : Type) (C : Positive α) (v : α → Nat),
        ControlledDerivation B H rho (eta + (positiveHeight C : Ordinal.{0}))
          (insert (dual (positiveValue P v C)) (insert (positiveValue Q v C) Gamma))

end LogicLineages.PersistentMarking.Paper16ID1PositiveMonotonicityTargetsV1
