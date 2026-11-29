module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1TranslationShapeProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1TranslationShapeTargetsV1

theorem exact_TranslationRankSkeleton : TranslationRankSkeleton := by
  intro alpha n phi
  induction phi with
  | falsum => intro a v xs positive; cases positive <;> rfl
  | equal t u => intro a v xs positive; rfl
  | rel R ts => intro a v xs positive; cases R; rfl
  | imp p q ihp ihq => intro a v xs positive; cases positive <;> simp only [translate, rank, ihp, ihq, rankSkeleton]
  | all p ih => intro a v xs positive; cases positive <;> simp [translate, rank, ih, rankSkeleton, ciSup_const]

theorem exact_TranslationParameters : TranslationParameters := by
  intro alpha n phi
  induction phi with
  | falsum => intro a v xs positive; cases positive <;> rfl
  | equal t u => intro a v xs positive; rfl
  | rel R ts => intro a v xs positive; cases R; rfl
  | imp p q ihp ihq =>
    intro a v xs positive
    cases positive <;> cases hp : hasPredicate p <;> cases hq : hasPredicate q <;>
      simp [translate, parameters, ihp, ihq, hasPredicate, hp, hq]
  | all p ih =>
    intro a v xs positive
    cases positive <;> cases hp : hasPredicate p <;>
      ext b <;> simp [translate, parameters, ih, hasPredicate, hp]

#print axioms exact_TranslationRankSkeleton
#print axioms exact_TranslationParameters

end LogicLineages.PersistentMarking.Paper16ID1TranslationShapeProofV1
