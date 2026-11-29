module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationTargetsV1
public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledDerivationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1TranslationShapeTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1
open scoped Ordinal

def hasPredicate {α : Type} : {n : Nat} → language.BoundedFormula α n → Bool
  | _, .falsum => false
  | _, .equal _ _ => false
  | _, .rel _ _ => true
  | _, .imp p q => hasPredicate p || hasPredicate q
  | _, .all p => hasPredicate p

noncomputable def rankSkeleton {α : Type} (a : Ordinal.{0}) :
    {n : Nat} → language.BoundedFormula α n → Ordinal.{0}
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => ω * a
  | _, .imp p q => max (rankSkeleton a p) (rankSkeleton a q) + 1
  | _, .all p => rankSkeleton a p + 1

def TranslationRankSkeleton : Prop :=
  ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n) (a : Ordinal.{0})
    (v : α → Nat) (xs : Fin n → Nat) (positive : Bool),
    rank (translate a v phi xs positive) = rankSkeleton a phi

def TranslationParameters : Prop :=
  ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n) (a : Ordinal.{0})
    (v : α → Nat) (xs : Fin n → Nat) (positive : Bool),
    parameters (translate a v phi xs positive) = if hasPredicate phi then {a} else ∅

end LogicLineages.PersistentMarking.Paper16ID1TranslationShapeTargetsV1
