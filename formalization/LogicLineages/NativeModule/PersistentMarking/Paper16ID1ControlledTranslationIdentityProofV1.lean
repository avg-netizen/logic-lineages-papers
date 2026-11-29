module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledIdentityStepProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledStageIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1
import Lean.Elab.Tactic.Omega

public section
namespace LogicLineages.PersistentMarking.Paper16ID1ControlledTranslationIdentityProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryDecompositionTargetsV1
open Paper16ID1InfinitaryTranslationTargetsV1 Paper16ID1TranslationShapeTargetsV1
open Paper16ID1InfinitaryRankTargetsV1 Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1ControlledArithmeticTargetsV1 Paper16ID1TautologyHeightTargetsV1
open Paper16ID1TautologyHeightProofV1 Paper16ID1ControlledIdentityStepProofV1
open Paper16ID1ControlledStageIdentityProofV1 Paper16ID1InfinitaryTranslationProofV1
open scoped Ordinal

theorem exact_ControlledTranslationIdentity : ControlledTranslationIdentity := by
  classical
  intro B H laws arithmetic a
  refine Ordinal.lt_wf.induction (C := fun a =>
    ∀ (alpha : Type) (n : Nat) (phi : language.BoundedFormula alpha n)
      (v : alpha → Nat) (xs : Fin n → Nat) (Gamma : Set InfFormula),
      translate a v phi xs true ∈ Gamma → translate a v phi xs false ∈ Gamma →
      ControlledDerivation B H 0 (tautologyHeight a phi) Gamma) a ?_
  intro a earlier alpha n phi
  induction phi with
  | falsum =>
    intro v xs Gamma positive negative
    simpa only [tautologyHeight, tautologyBase, hasPredicate, formulaSize,
      Bool.false_eq_true, if_false, Nat.mul_zero, Nat.cast_zero, add_zero] using
      controlled_literal_identity B H arithmetic false Gamma positive negative
  | equal t u =>
    intro v xs Gamma positive negative
    have done : ControlledDerivation B H 0 0 Gamma := by
      by_cases equal : termValue t (Sum.elim v xs) = termValue u (Sum.elim v xs)
      · exact controlled_literal_identity B H arithmetic true Gamma
          (by simpa [translate, equal] using positive) (by simpa [translate, equal] using negative)
      · exact controlled_literal_identity B H arithmetic false Gamma
          (by simpa [translate, equal] using positive) (by simpa [translate, equal] using negative)
    simpa only [tautologyHeight, tautologyBase, hasPredicate, formulaSize,
      Bool.false_eq_true, if_false, Nat.mul_zero, Nat.cast_zero, add_zero] using done
  | rel R ts =>
    intro v xs Gamma positive negative
    cases R
    simpa only [tautologyHeight, tautologyBase, hasPredicate, formulaSize,
      if_true, Nat.mul_zero, Nat.cast_zero, add_zero] using
      controlled_stage_identity B H laws arithmetic a (termValue (ts 0) (Sum.elim v xs)) Gamma
        positive negative (fun b below Delta pos neg => earlier b below (Fin 1) 0 B.formula
          ![termValue (ts 0) (Sum.elim v xs)] Fin.elim0 Delta pos neg)
  | imp p q ihp ihq =>
    intro v xs Gamma positive negative
    have dualPrincipal : dual (translate a v (p.imp q) xs false) = translate a v (p.imp q) xs true := by
      simpa only [Bool.not_false] using (exact_TranslationDual alpha _ (p.imp q) a v xs false).symm
    refine controlled_identity_step B H laws arithmetic (translate a v (p.imp q) xs false) Gamma
      (tautologyHeight a (p.imp q)) rfl negative (by rw [dualPrincipal]; exact positive)
      (exact_TautologyHeightMember H laws arithmetic alpha _ (p.imp q) a v xs false Gamma negative)
      (fun i => if i.down then tautologyHeight a p else tautologyHeight a q) ?_ ?_
    · intro i
      rcases i with ⟨b⟩
      cases b
      · exact height_step a (hasPredicate q) (hasPredicate (p.imp q)) (formulaSize q) (formulaSize (p.imp q))
          (by intro hq; simp only [hasPredicate, hq, Bool.or_true]) (by simp only [formulaSize]; omega)
      · exact height_step a (hasPredicate p) (hasPredicate (p.imp q)) (formulaSize p) (formulaSize (p.imp q))
          (by intro hp; simp only [hasPredicate, hp, Bool.true_or]) (by simp only [formulaSize]; omega)
    · intro i
      rcases i with ⟨b⟩
      cases b
      · change ControlledDerivation B H 0 (tautologyHeight a q)
          (insert (dual (translate a v q xs false)) (insert (translate a v q xs false) Gamma))
        rw [← exact_TranslationDual alpha _ q a v xs false]
        exact ihq v xs _ (Set.mem_insert _ _) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · change ControlledDerivation B H 0 (tautologyHeight a p)
          (insert (dual (translate a v p xs true)) (insert (translate a v p xs true) Gamma))
        rw [← exact_TranslationDual alpha _ p a v xs true]
        exact ihp v xs _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)
  | all p ih =>
    intro v xs Gamma positive negative
    have dualPrincipal : dual (translate a v (BoundedFormula.all p) xs true) =
        translate a v (BoundedFormula.all p) xs false := by
      simpa only [Bool.not_true] using
        (exact_TranslationDual alpha _ (BoundedFormula.all p) a v xs true).symm
    refine controlled_identity_step B H laws arithmetic (translate a v (BoundedFormula.all p) xs true) Gamma
      (tautologyHeight a (BoundedFormula.all p)) rfl positive (by rw [dualPrincipal]; exact negative)
      (exact_TautologyHeightMember H laws arithmetic alpha _ (BoundedFormula.all p) a v xs true Gamma positive)
      (fun _ => tautologyHeight a p) ?_ ?_
    · intro i
      exact height_step a (hasPredicate p) (hasPredicate (BoundedFormula.all p))
        (formulaSize p) (formulaSize (BoundedFormula.all p)) (fun h => h) (by simp only [formulaSize]; omega)
    · intro i
      change ControlledDerivation B H 0 (tautologyHeight a p)
        (insert (dual (translate a v p (Fin.snoc xs i.down) true))
          (insert (translate a v p (Fin.snoc xs i.down) true) Gamma))
      rw [← exact_TranslationDual alpha _ p a v (Fin.snoc xs i.down) true]
      exact ih v (Fin.snoc xs i.down) _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (Set.mem_insert _ _)

#print axioms exact_ControlledTranslationIdentity

end LogicLineages.PersistentMarking.Paper16ID1ControlledTranslationIdentityProofV1
