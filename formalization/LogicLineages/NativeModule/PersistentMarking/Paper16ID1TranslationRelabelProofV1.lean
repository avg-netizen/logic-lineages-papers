module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationRelabelTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1TranslationRelabelProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1TranslationRelabelTargetsV1

@[simp] theorem translate_castLE_of_eq {α : Type} {m n : Nat} (h : m = n)
    {h' : m ≤ n} (phi : language.BoundedFormula α m) (a : Ordinal.{0})
    (v : α → Nat) (xs : Fin n → Nat) (positive : Bool) :
    translate a v (phi.castLE h') xs positive =
      translate a v phi (xs ∘ Fin.cast h) positive := by
  subst h
  simp only [BoundedFormula.castLE_rfl, Fin.cast_refl, Function.comp_id]

theorem exact_TranslationMapAdd : TranslationMapAdd := by
  intro alpha beta k ft v w same stable n phi
  induction phi with
  | falsum => intro a xs positive; rfl
  | equal t u =>
    intro a xs positive
    simp only [BoundedFormula.mapTermRel, translate, same]
  | rel R ts =>
    intro a xs positive
    cases R
    simp only [BoundedFormula.mapTermRel, translate, id_eq, same]
  | imp p q ihp ihq =>
    intro a xs positive
    cases positive <;> simp only [BoundedFormula.mapTermRel, translate, ihp, ihq]
  | all p ih =>
    intro a xs positive
    cases positive <;>
      simp [BoundedFormula.mapTermRel, translate, ih, stable]

theorem exact_TranslationRelabel : TranslationRelabel := by
  intro alpha beta m n phi f a v xs positive
  letI := naturalStructure (fun _ => False)
  unfold BoundedFormula.relabel
  apply exact_TranslationMapAdd <;>
    simp [termValue, Term.realize_relabel]

#print axioms exact_TranslationMapAdd
#print axioms exact_TranslationRelabel

end LogicLineages.PersistentMarking.Paper16ID1TranslationRelabelProofV1
