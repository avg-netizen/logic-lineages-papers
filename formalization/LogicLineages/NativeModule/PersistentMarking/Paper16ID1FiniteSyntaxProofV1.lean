module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxTargetsV2
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationRelabelProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationSubstitutionProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteSyntaxProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators SourceComputabilityFormulaSupportProof ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteSyntaxTargetsV2 Paper16ID1TranslationRelabelProofV1
open Paper16ID1TranslationSubstitutionProofV1

theorem exact_FormulaTranslationRelabel : FormulaTranslationRelabel := by
  intro alpha beta phi f a v positive
  unfold FirstOrder.Language.Formula.relabel
  rw [exact_TranslationRelabel]
  rfl

theorem exact_AllOneTranslation : AllOneTranslation := by
  intro alpha phi a v positive
  have branch (m : Nat) (sign : Bool) :
      translate a v (BoundedFormula.relabel (id : alpha ⊕ Fin 1 → alpha ⊕ Fin 1) phi)
        (Fin.snoc (Fin.elim0 : Fin 0 → Nat) m) sign =
      translate a (Sum.elim v ![m]) phi Fin.elim0 sign := by
    rw [exact_TranslationRelabel]
    congr 1
    · funext x
      cases x with
      | inl x => rfl
      | inr x =>
        have equal : x = 0 := Subsingleton.elim _ _
        subst x
        rfl
    · exact Subsingleton.elim _ _
  cases positive <;>
    simp only [allOne, BoundedFormula.alls, translate, Bool.false_eq_true, if_false, if_true] <;>
    congr 1 <;> funext m <;> exact branch m _

theorem exact_InstantiateTranslation : InstantiateTranslation := by
  intro alpha phi t a v positive
  unfold instantiate
  rw [exact_TranslationSubstitution]
  congr 1
  funext x
  cases x with
  | inl x => rfl
  | inr x =>
    have equal : x = 0 := Subsingleton.elim _ _
    subst x
    rfl

theorem translate_weaken {alpha : Type} (phi : Formula alpha) (a : Ordinal.{0})
    (v : alpha → Nat) (m : Nat) (positive : Bool) :
    translate a (Sum.elim v ![m]) (weaken phi) Fin.elim0 positive =
      translate a v phi Fin.elim0 positive := by
  exact exact_FormulaTranslationRelabel _ _ phi Sum.inl a (Sum.elim v ![m]) positive

#print axioms exact_FormulaTranslationRelabel
#print axioms exact_AllOneTranslation
#print axioms exact_InstantiateTranslation
#print axioms translate_weaken

end LogicLineages.PersistentMarking.Paper16ID1FiniteSyntaxProofV1
