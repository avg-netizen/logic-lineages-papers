module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationTargetsV1

/-! Exact syntactic relabelling targets for the unchanged bounded first-order
grammar. The bound cast in the auxiliary map is only an associativity cast. -/

@[expose] public section
namespace LogicLineages.PersistentMarking.Paper16ID1TranslationRelabelTargetsV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryTranslationTargetsV1

def TranslationMapAdd : Prop :=
  ∀ (α β : Type) (k : Nat)
    (ft : ∀ n, language.Term (α ⊕ Fin n) → language.Term (β ⊕ Fin (k + n)))
    (v : ∀ {n}, (Fin (k + n) → Nat) → α → Nat) (w : β → Nat),
    (∀ (n : Nat) (t : language.Term (α ⊕ Fin n)) (xs : Fin (k + n) → Nat),
      termValue (ft n t) (Sum.elim w xs) =
        termValue t (Sum.elim (v xs) (xs ∘ Fin.natAdd k))) →
    (∀ (n : Nat) (xs : Fin (k + n) → Nat) (x : Nat),
      @v (n + 1) (Fin.snoc xs x) = v xs) →
    ∀ (n : Nat) (phi : language.BoundedFormula α n) (a : Ordinal.{0})
      (xs : Fin (k + n) → Nat) (positive : Bool),
      translate a w
        (phi.mapTermRel ft (fun _ => id)
          (fun _ => BoundedFormula.castLE (Nat.add_assoc _ _ _).symm.le)) xs positive =
        translate a (v xs) phi (xs ∘ Fin.natAdd k) positive

def TranslationRelabel : Prop :=
  ∀ (α β : Type) (m n : Nat) (phi : language.BoundedFormula α n)
    (f : α → β ⊕ Fin m) (a : Ordinal.{0}) (v : β → Nat)
    (xs : Fin (m + n) → Nat) (positive : Bool),
    translate a v (phi.relabel f) xs positive =
      translate a (Sum.elim v (xs ∘ Fin.castAdd n) ∘ f) phi
        (xs ∘ Fin.natAdd m) positive

end LogicLineages.PersistentMarking.Paper16ID1TranslationRelabelTargetsV1
