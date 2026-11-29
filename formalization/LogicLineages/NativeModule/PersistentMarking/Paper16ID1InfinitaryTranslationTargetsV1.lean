module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryFormulaTargetsV1

/-! Literal translation of the existing first-order syntax into signed
infinitary formulas. Natural quantifiers become actual countable families;
the unique inductive predicate becomes the existing strict stage union. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryTranslationTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1

def termValue {α : Type} (t : language.Term α) (v : α → Nat) : Nat :=
  letI := naturalStructure (fun _ => False)
  t.realize v

def signedTruth (positive : Bool) (P : Prop) : Prop := if positive then P else ¬ P

def translate {α : Type} (a : Ordinal.{0}) (v : α → Nat) :
    {n : Nat} → language.BoundedFormula α n → (Fin n → Nat) → Bool → InfFormula
  | _, .falsum, _, positive => .literal (!positive)
  | _, .equal t u, xs, positive =>
      .literal (if positive then decide (termValue t (Sum.elim v xs) = termValue u (Sum.elim v xs))
        else decide (termValue t (Sum.elim v xs) ≠ termValue u (Sum.elim v xs)))
  | _, .rel R ts, xs, positive => match R with
      | .predicate => .member a (termValue (ts 0) (Sum.elim v xs)) positive
  | _, .imp p q, xs, true => .disjunction (translate a v p xs false) (translate a v q xs true)
  | _, .imp p q, xs, false => .conjunction (translate a v p xs true) (translate a v q xs false)
  | _, .all p, xs, true => .universal (fun m => translate a v p (Fin.snoc xs m) true)
  | _, .all p, xs, false => .existential (fun m => translate a v p (Fin.snoc xs m) false)

def TranslationTruth : Prop :=
  ∀ (B : Positive (Fin 1)) (α : Type) (n : Nat) (phi : language.BoundedFormula α n)
    (a : Ordinal.{0}) (v : α → Nat) (xs : Fin n → Nat) (positive : Bool),
    letI := naturalStructure (belowStage B a)
    truth B (translate a v phi xs positive) ↔ signedTruth positive (phi.Realize v xs)

def TranslationDual : Prop :=
  ∀ (α : Type) (n : Nat) (phi : language.BoundedFormula α n)
    (a : Ordinal.{0}) (v : α → Nat) (xs : Fin n → Nat) (positive : Bool),
    translate a v phi xs (!positive) = dual (translate a v phi xs positive)

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryTranslationTargetsV1
