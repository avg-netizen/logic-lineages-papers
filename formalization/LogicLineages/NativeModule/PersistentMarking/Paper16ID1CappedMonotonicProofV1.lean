module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1SemanticCollapseTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1CappedMonotonicProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1BoundedTruthTargetsV1

theorem capped_translation (B : Positive (Fin 1)) (Omega theta : Ordinal.{0}) {α : Type} {n : Nat}
    (phi : language.BoundedFormula α n) : ∀ (a : Ordinal.{0}) (v : α → Nat) (xs : Fin n → Nat) (positive : Bool),
      cappedTruth B Omega theta (translate a v phi xs positive) ↔
        truth B (translate (if a = Omega then theta else a) v phi xs positive) := by
  induction phi with
  | falsum => intro a v xs positive; cases positive <;> rfl
  | equal t u => intro a v xs positive; rfl
  | rel R ts => intro a v xs positive; cases R; rfl
  | imp p q ihp ihq =>
    intro a v xs positive
    cases positive
    · exact and_congr (ihp a v xs true) (ihq a v xs false)
    · exact or_congr (ihp a v xs false) (ihq a v xs true)
  | all p ih =>
    intro a v xs positive
    cases positive
    · exact exists_congr (fun m => ih a v (Fin.snoc xs m) false)
    · exact forall_congr' (fun m => ih a v (Fin.snoc xs m) true)

theorem capped_monotone (B : Positive (Fin 1)) (Omega theta tau : Ordinal.{0}) (p : InfFormula)
    (fragment : OmegaFragment Omega p) (below : theta ≤ tau) :
    cappedTruth B Omega theta p → cappedTruth B Omega tau p := by
  induction p with
  | literal b => exact id
  | member a n positive =>
    cases positive
    · have different : a ≠ Omega := ne_of_lt fragment
      simp only [cappedTruth, Bool.false_eq_true, if_false, if_neg different]
      exact id
    · by_cases same : a = Omega
      · simp only [cappedTruth, if_true, if_pos same]
        rintro ⟨b, hb, staged⟩
        exact ⟨b, hb.trans_le below, staged⟩
      · simp only [cappedTruth, if_true, if_neg same]
        exact id
  | conjunction p q ihp ihq => exact fun h => ⟨ihp fragment.1 h.1, ihq fragment.2 h.2⟩
  | disjunction p q ihp ihq =>
    rintro (left | right)
    · exact Or.inl (ihp fragment.1 left)
    · exact Or.inr (ihq fragment.2 right)
  | universal f ih => exact fun h n => ih n (fragment n) (h n)
  | existential f ih => rintro ⟨n, hn⟩; exact ⟨n, ih n (fragment n) hn⟩

#print axioms capped_translation
#print axioms capped_monotone

end LogicLineages.PersistentMarking.Paper16ID1CappedMonotonicProofV1
