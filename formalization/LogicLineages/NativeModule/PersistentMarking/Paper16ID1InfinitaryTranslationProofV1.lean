module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1

theorem termValue_eq {α : Type} (t : language.Term α) (v : α → Nat) (P : Nat → Prop) :
    letI := naturalStructure P
    termValue t v = t.realize v := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    cases f with
    | zero => rfl
    | succ => exact congrArg Nat.succ (ih 0)
    | add => exact congrArg₂ Nat.add (ih 0) (ih 1)
    | mul => exact congrArg₂ Nat.mul (ih 0) (ih 1)

theorem exact_TranslationTruth : TranslationTruth := by
  classical
  intro B alpha n phi
  induction phi with
  | falsum => intro a v xs positive; cases positive <;> simp [translate, truth, signedTruth, BoundedFormula.Realize]
  | equal t u =>
    intro a v xs positive
    cases positive <;> simp [translate, truth, signedTruth, BoundedFormula.Realize, termValue_eq _ _ (belowStage B a)]
  | rel R ts =>
    intro a v xs positive
    cases R
    cases positive <;> simp [translate, truth, signedTruth, BoundedFormula.Realize, naturalStructure,
      termValue_eq _ _ (belowStage B a)] <;> rfl
  | imp p q ihp ihq =>
    intro a v xs positive
    cases positive <;> simp only [translate, truth, ihp, ihq, signedTruth, Bool.false_eq_true, if_false, if_true,
      BoundedFormula.Realize] <;> tauto
  | all p ih =>
    intro a v xs positive
    cases positive <;> simp only [translate, truth, ih, signedTruth, Bool.false_eq_true, if_false, if_true,
      BoundedFormula.Realize, not_forall]

theorem exact_TranslationDual : TranslationDual := by
  intro alpha n phi
  induction phi with
  | falsum => intro a v xs positive; cases positive <;> rfl
  | equal t u => intro a v xs positive; cases positive <;> simp [translate, dual]
  | rel R ts => intro a v xs positive; cases R; rfl
  | imp p q ihp ihq =>
    intro a v xs positive
    cases positive <;> simp only [translate, dual] <;>
      first | exact congrArg₂ _ (ihp a v xs false) (ihq a v xs true)
            | exact congrArg₂ _ (ihp a v xs true) (ihq a v xs false)
  | all p ih =>
    intro a v xs positive
    cases positive <;> simp only [Bool.not_false, Bool.not_true, translate, dual] <;> congr 1 <;> funext m
    · exact ih a v (Fin.snoc xs m) false
    · exact ih a v (Fin.snoc xs m) true

#print axioms exact_TranslationTruth
#print axioms exact_TranslationDual

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1
