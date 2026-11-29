module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1BoundedTruthTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveFragmentTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryTranslationTargetsV1 Paper16ID1BoundedTruthTargetsV1

def polarity {α : Type} (positive : Bool) : {n : Nat} → language.BoundedFormula α n → Prop
  | _, .falsum => True
  | _, .equal _ _ => True
  | _, .rel _ _ => positive = true
  | _, .imp p q => polarity (!positive) p ∧ polarity positive q
  | _, .all p => polarity positive p

def PositiveBodyPolarity : Prop := ∀ (α : Type) (B : Positive α), polarity true B.formula

def PolarityFragment : Prop :=
  ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n) (Omega a : Ordinal.{0})
    (v : α → Nat) (xs : Fin n → Nat) (positive : Bool),
    polarity positive phi → a ≤ Omega → OmegaFragment Omega (translate a v phi xs positive)

def PositiveBodyFragment : Prop := ∀ (α : Type) (B : Positive α) (Omega a : Ordinal.{0}) (v : α → Nat),
  a ≤ Omega → OmegaFragment Omega (translate a v B.formula Fin.elim0 true)

end LogicLineages.PersistentMarking.Paper16ID1PositiveFragmentTargetsV1
