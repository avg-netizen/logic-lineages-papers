module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationSubstitutionTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1TranslationSubstitutionProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1TranslationSubstitutionTargetsV1

theorem exact_TranslationMapTerms : TranslationMapTerms := by
  intro alpha beta ft v w same n phi
  induction phi with
  | falsum => intro a xs positive; rfl
  | equal t u => intro a xs positive; simp only [BoundedFormula.mapTermRel, translate, same]
  | rel R ts => intro a xs positive; cases R; simp only [BoundedFormula.mapTermRel, translate, id_eq, same]
  | imp p q ihp ihq => intro a xs positive; cases positive <;> simp only [BoundedFormula.mapTermRel, translate, ihp, ihq]
  | all p ih =>
    intro a xs positive
    cases positive <;> simp only [BoundedFormula.mapTermRel, id_eq, translate] <;> congr 1 <;> funext m
    · exact ih a (Fin.snoc xs m) false
    · exact ih a (Fin.snoc xs m) true

theorem exact_TranslationSubstitution : TranslationSubstitution := by
  intro alpha beta n phi sigma a v xs positive
  letI := naturalStructure (fun _ => False)
  unfold BoundedFormula.subst
  apply exact_TranslationMapTerms
  intro k t ys
  unfold termValue
  rw [Term.realize_subst]
  congr 1
  funext x
  cases x with
  | inl x => simp only [Function.comp_apply, Term.realize_relabel, Function.comp_def, Sum.elim_inl]
  | inr x => rfl

#print axioms exact_TranslationMapTerms
#print axioms exact_TranslationSubstitution

end LogicLineages.PersistentMarking.Paper16ID1TranslationSubstitutionProofV1
