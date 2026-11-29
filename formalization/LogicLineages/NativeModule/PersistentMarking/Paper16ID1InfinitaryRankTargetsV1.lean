module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryRankTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open scoped Ordinal

def formulaSize {α : Type} : {n : Nat} → language.BoundedFormula α n → Nat
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp p q => formulaSize p + formulaSize q + 1
  | _, .all p => formulaSize p + 1

def TranslationRank : Prop :=
  ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n)
    (a : Ordinal.{0}) (v : α → Nat) (xs : Fin n → Nat) (positive : Bool),
    rank (translate a v phi xs positive) ≤ ω * a + (formulaSize phi : Ordinal.{0})

def LowerStageTranslationRank : Prop :=
  ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n)
    (a b : Ordinal.{0}) (v : α → Nat) (xs : Fin n → Nat) (positive : Bool),
    b < a → rank (translate b v phi xs positive) < ω * a

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryRankTargetsV1
