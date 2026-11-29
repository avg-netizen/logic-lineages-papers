module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledArithmeticTargetsV1

/-! Compound arithmetic truth is to be proved by logical rules, never accepted
as an initial axiom. The height is the actual finite first-order formula size. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1ArithmeticTruthTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1InfinitaryRankTargetsV1 Paper16ID1TranslationShapeTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1

def ArithmeticTranslationDerivation : Prop :=
  ∀ (B : Positive (Fin 1)) (H : OrdinalOperator), ArithmeticHullLaws H →
    ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n), hasPredicate phi = false →
      ∀ (a : Ordinal.{0}) (v : α → Nat) (xs : Fin n → Nat) (sign : Bool) (Gamma : Set InfFormula),
        translate a v phi xs sign ∈ Gamma → truth B (translate a v phi xs sign) →
        ControlledDerivation B H 0 (formulaSize phi : Ordinal.{0}) Gamma

end LogicLineages.PersistentMarking.Paper16ID1ArithmeticTruthTargetsV1
