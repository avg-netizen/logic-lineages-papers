module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationTargetsV1

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1TranslationSubstitutionTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryTranslationTargetsV1

def TranslationMapTerms : Prop :=
  ∀ (α β : Type) (ft : ∀ n, language.Term (α ⊕ Fin n) → language.Term (β ⊕ Fin n))
    (v : α → Nat) (w : β → Nat),
    (∀ (n : Nat) (t : language.Term (α ⊕ Fin n)) (xs : Fin n → Nat),
      termValue (ft n t) (Sum.elim w xs) = termValue t (Sum.elim v xs)) →
    ∀ (n : Nat) (phi : language.BoundedFormula α n) (a : Ordinal.{0}) (xs : Fin n → Nat) (positive : Bool),
      translate a w (phi.mapTermRel ft (fun _ => id) (fun _ => id)) xs positive =
        translate a v phi xs positive

def TranslationSubstitution : Prop :=
  ∀ (α β : Type) (n : Nat) (phi : language.BoundedFormula α n) (sigma : α → language.Term β)
    (a : Ordinal.{0}) (v : β → Nat) (xs : Fin n → Nat) (positive : Bool),
    translate a v (phi.subst sigma) xs positive =
      translate a (fun x => termValue (sigma x) v) phi xs positive

end LogicLineages.PersistentMarking.Paper16ID1TranslationSubstitutionTargetsV1
