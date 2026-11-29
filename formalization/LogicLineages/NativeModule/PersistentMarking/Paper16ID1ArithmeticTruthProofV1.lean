module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ArithmeticTruthTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeProofV1
import Lean.Elab.Tactic.Omega

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ArithmeticTruthProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1InfinitaryRankTargetsV1 Paper16ID1TranslationShapeTargetsV1
open Paper16ID1InfinitaryDecompositionTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1ArithmeticTruthTargetsV1
open Paper16ID1TautologyHeightProofV1 Paper16ID1TranslationShapeProofV1

theorem literal_from_truth {B H Gamma} (arithmetic : ArithmeticHullLaws H) (b : Bool)
    (member : InfFormula.literal b ∈ Gamma) (present : truth B (.literal b)) :
    ControlledDerivation B H 0 0 Gamma := by
  have equal : b = true := present
  subst b
  exact .conjunction (.literal true) (arithmetic.zero _) member rfl
    (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)

theorem empty_parameters {α : Type} {n : Nat} (phi : language.BoundedFormula α n)
    (free : hasPredicate phi = false) (a : Ordinal.{0}) (v : α → Nat)
    (xs : Fin n → Nat) (sign : Bool) : parameters (translate a v phi xs sign) = ∅ := by
  rw [exact_TranslationParameters, free]
  rfl

theorem exact_ArithmeticTranslationDerivation : ArithmeticTranslationDerivation := by
  classical
  intro B H arithmetic alpha n phi
  induction phi with
  | falsum =>
    intro free a v xs sign Gamma member present
    exact literal_from_truth arithmetic (!sign) member present
  | equal t u =>
    intro free a v xs sign Gamma member present
    exact literal_from_truth arithmetic _ member present
  | rel R ts => intro free; cases free
  | imp p q ihp ihq =>
    intro free a v xs sign Gamma member present
    have parts : hasPredicate p = false ∧ hasPredicate q = false := by
      simpa only [hasPredicate, Bool.or_eq_false_iff] using free
    have leftBelow : (formulaSize p : Ordinal.{0}) < (formulaSize (p.imp q) : Ordinal.{0}) := by
      exact_mod_cast (show formulaSize p < formulaSize (p.imp q) by simp only [formulaSize]; omega)
    have rightBelow : (formulaSize q : Ordinal.{0}) < (formulaSize (p.imp q) : Ordinal.{0}) := by
      exact_mod_cast (show formulaSize q < formulaSize (p.imp q) by simp only [formulaSize]; omega)
    have heightMember := natural_member arithmetic (sequentParameters Gamma) (formulaSize (p.imp q))
    cases sign
    · change truth B (translate a v p xs true) ∧ truth B (translate a v q xs false) at present
      refine .conjunction (translate a v (p.imp q) xs false) heightMember member rfl
        (fun i => if i.down then (formulaSize p : Ordinal.{0}) else (formulaSize q : Ordinal.{0})) ?_ ?_
      · rintro ⟨b⟩; cases b
        · exact rightBelow
        · exact leftBelow
      · rintro ⟨b⟩; cases b
        · exact ihq parts.2 a v xs false _ (Set.mem_insert _ _) present.2
        · exact ihp parts.1 a v xs true _ (Set.mem_insert _ _) present.1
    · change truth B (translate a v p xs false) ∨ truth B (translate a v q xs true) at present
      rcases present with leftTrue | rightTrue
      · refine .disjunction (translate a v (p.imp q) xs true) heightMember member rfl ⟨true⟩ ?_
          leftBelow (ihp parts.1 a v xs false _ (Set.mem_insert _ _) leftTrue)
        change parameters (translate a v p xs false) ⊆ _
        rw [empty_parameters p parts.1]
        exact Set.empty_subset _
      · refine .disjunction (translate a v (p.imp q) xs true) heightMember member rfl ⟨false⟩ ?_
          rightBelow (ihq parts.2 a v xs true _ (Set.mem_insert _ _) rightTrue)
        change parameters (translate a v q xs true) ⊆ _
        rw [empty_parameters q parts.2]
        exact Set.empty_subset _
  | all p ih =>
    intro free a v xs sign Gamma member present
    have below : (formulaSize p : Ordinal.{0}) < (formulaSize (BoundedFormula.all p) : Ordinal.{0}) := by
      exact_mod_cast (show formulaSize p < formulaSize (BoundedFormula.all p) by simp only [formulaSize]; omega)
    have heightMember := natural_member arithmetic (sequentParameters Gamma) (formulaSize (BoundedFormula.all p))
    cases sign
    · change ∃ m, truth B (translate a v p (Fin.snoc xs m) false) at present
      obtain ⟨m, present⟩ := present
      refine .disjunction (translate a v (BoundedFormula.all p) xs false) heightMember member rfl ⟨m⟩ ?_
        below (ih free a v (Fin.snoc xs m) false _ (Set.mem_insert _ _) present)
      change parameters (translate a v p (Fin.snoc xs m) false) ⊆ _
      rw [empty_parameters p free]
      exact Set.empty_subset _
    · change ∀ m, truth B (translate a v p (Fin.snoc xs m) true) at present
      exact .conjunction (translate a v (BoundedFormula.all p) xs true) heightMember member rfl
        (fun _ => (formulaSize p : Ordinal.{0})) (fun _ => below)
        (fun i => ih free a v (Fin.snoc xs i.down) true _ (Set.mem_insert _ _) (present i.down))

theorem arithmetic_hasPredicate {α : Type} {n : Nat}
    (phi : LogicLineages.OrdinalComparison.TerminationOrdering.OrdinaryArithmetic.arithmeticLanguage.BoundedFormula α n) :
    hasPredicate (arithmeticEmbedding.onBoundedFormula phi) = false := by
  induction phi with
  | falsum => rfl
  | equal t u => rfl
  | rel R ts => exact nomatch R
  | imp p q ihp ihq => simp only [LHom.onBoundedFormula, hasPredicate, ihp, ihq, Bool.false_or]
  | all p ih => exact ih

#print axioms exact_ArithmeticTranslationDerivation
#print axioms arithmetic_hasPredicate

end LogicLineages.PersistentMarking.Paper16ID1ArithmeticTruthProofV1
