module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSyntaxProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledTranslationIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteEqualityProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1 Paper16ID1FiniteSequentTargetsV1
open Paper16ID1FiniteSyntaxProofV1 Paper16ID1UniformIdentityProofV1 Paper16ID1FiniteBoundsProofV1
open Paper16ID1ControlledTranslationIdentityProofV1 Paper16ID1InfinitaryTranslationProofV1
open Paper16ID1TautologyHeightTargetsV1

theorem translate_equality {α : Type} (t u : language.Term α) (a : Ordinal.{0}) (v : α → Nat) (sign : Bool) :
    translate a v (t.equal u) Fin.elim0 sign = .literal
      (if sign then decide (termValue t v = termValue u v) else decide (termValue t v ≠ termValue u v)) := by
  letI := naturalStructure (fun _ => False)
  simp only [FirstOrder.Language.Term.equal, FirstOrder.Language.Term.bdEqual,
    translate, termValue, FirstOrder.Language.Term.realize_relabel]
  rfl

theorem uniform_equality_substitutivity (B : Positive (Fin 1)) {α : Type}
    (theta : Formula (α ⊕ Fin 1)) (t u : language.Term α) :
    UniformDerivable B (fun v : α → Nat =>
      {translate largeStage v (t.equal u) Fin.elim0 false,
        translate largeStage v (instantiate theta t) Fin.elim0 false,
        translate largeStage v (instantiate theta u) Fin.elim0 true}) := by
  classical
  refine ⟨0, tautologyHeight largeStage theta, tautology_height_below theta, tautology_height_base theta, ?_⟩
  intro v
  by_cases equal : termValue t v = termValue u v
  · have posSame : translate largeStage v (instantiate theta u) Fin.elim0 true =
        translate largeStage (Sum.elim v ![termValue t v]) theta Fin.elim0 true := by
      rw [exact_InstantiateTranslation, ← equal]
    have negSame : translate largeStage v (instantiate theta t) Fin.elim0 false =
        translate largeStage (Sum.elim v ![termValue t v]) theta Fin.elim0 false :=
      exact_InstantiateTranslation α theta t largeStage v false
    apply raise_cut_rank (exact_ControlledTranslationIdentity B baseOperator base_skolem base_arithmetic
      largeStage (α ⊕ Fin 1) 0 theta (Sum.elim v ![termValue t v]) Fin.elim0 _ ?_ ?_) zero_le
    · rw [← posSame]
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · rw [← negSame]
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · have literalSame : translate largeStage v (t.equal u) Fin.elim0 false = .literal true := by
      rw [translate_equality]
      simp [equal]
    refine .conjunction (.literal true) (member_at (tautology_height_base theta) _) ?_ rfl
      (fun index => nomatch index) (fun index => nomatch index) (fun index => nomatch index)
    rw [← literalSame]
    exact Set.mem_insert _ _

theorem uniform_equality_elimination {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (theta : Formula (α ⊕ Fin 1)) (t u : language.Term α)
    (equalityProof : UniformDerivable B (finiteSequent B Gamma (t.equal u)))
    (argument : UniformDerivable B (finiteSequent B Gamma (instantiate theta t))) :
    UniformDerivable B (finiteSequent B Gamma (instantiate theta u)) := by
  let Delta := finiteSequent B Gamma (instantiate theta u)
  let eqn := t.equal u
  let arg := instantiate theta t
  have sameEq (v : α → Nat) := exact_TranslationDual α 0 eqn largeStage v Fin.elim0 true
  have sameArg (v : α → Nat) := exact_TranslationDual α 0 arg largeStage v Fin.elim0 true
  simp only [Bool.not_true] at sameEq sameArg
  have first : UniformDerivable B (fun v => insert (translate largeStage v eqn Fin.elim0 false) (Delta v)) := by
    apply uniform_cut (fun v => insert (translate largeStage v eqn Fin.elim0 false) (Delta v))
      (fun v => translate largeStage v arg Fin.elim0 true)
      (Paper16ID1InfinitaryRankTargetsV1.formulaSize arg + 1)
      (fun v => translation_cut_bound arg v Fin.elim0 true)
      (fun v => translation_parameters_base arg v Fin.elim0 true)
    · exact uniform_weaken argument (by
        intro v p member
        dsimp [Delta, finiteSequent, arg] at member ⊢
        simp only [Set.mem_insert_iff] at member ⊢
        tauto)
    · have canonical : UniformDerivable B (fun v => insert (translate largeStage v arg Fin.elim0 false)
          (insert (translate largeStage v eqn Fin.elim0 false) (Delta v))) :=
        uniform_weaken (uniform_equality_substitutivity B theta t u) (by
          intro v p member
          dsimp [Delta, finiteSequent, arg, eqn] at member ⊢
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at member ⊢
          tauto)
      simpa only [sameArg] using canonical
  apply uniform_cut Delta (fun v => translate largeStage v eqn Fin.elim0 true)
    (Paper16ID1InfinitaryRankTargetsV1.formulaSize eqn + 1)
    (fun v => translation_cut_bound eqn v Fin.elim0 true)
    (fun v => translation_parameters_base eqn v Fin.elim0 true)
  · exact uniform_weaken equalityProof (by
      intro v p member
      dsimp [Delta, finiteSequent, eqn] at member ⊢
      simp only [Set.mem_insert_iff] at member ⊢
      tauto)
  · simpa only [sameEq] using first

#print axioms uniform_equality_substitutivity
#print axioms uniform_equality_elimination

end LogicLineages.PersistentMarking.Paper16ID1FiniteEqualityProofV1
