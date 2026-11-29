module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformPropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteProjectionProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1 Paper16ID1FiniteSequentTargetsV1
open Paper16ID1UniformLogicalProofV1 Paper16ID1UniformPropositionalProofV1
open Paper16ID1UniformIdentityProofV1 Paper16ID1FiniteBoundsProofV1 Paper16ID1InfinitaryTranslationProofV1

theorem uniform_conjunction_projection {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (phi psi : Formula α) (side : Bool)
    (derived : UniformDerivable B (finiteSequent B Gamma (phi ⊓ psi))) :
    UniformDerivable B (finiteSequent B Gamma (if side then phi else psi)) := by
  let Delta := finiteSequent B Gamma (if side then phi else psi)
  let p := fun v : α → Nat => translate largeStage v phi Fin.elim0 false
  let q := fun v : α → Nat => translate largeStage v psi Fin.elim0 false
  let tail := fun v => InfFormula.disjunction (q v) (.literal false)
  have first : UniformDerivable B (fun v => insert (.disjunction (p v) (tail v)) (Delta v)) := by
    cases side
    · have start : UniformDerivable B (fun v => insert (q v) (Delta v)) := by
        apply uniform_identity B psi id (fun _ => Fin.elim0)
        · intro v; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · intro v; exact Set.mem_insert _ _
      have lifted := uniform_disjunction Delta q (fun _ => .literal false) true
        (fun v => translation_parameters_base psi v Fin.elim0 false) start
      exact uniform_disjunction Delta p tail false
        (fun v => Set.union_subset (translation_parameters_base psi v Fin.elim0 false) (Set.empty_subset _)) lifted
    · have start : UniformDerivable B (fun v => insert (p v) (Delta v)) := by
        apply uniform_identity B phi id (fun _ => Fin.elim0)
        · intro v; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · intro v; exact Set.mem_insert _ _
      exact uniform_disjunction Delta p tail true (fun v => translation_parameters_base phi v Fin.elim0 false) start
  have both := uniform_conjunction Delta (fun v => .disjunction (p v) (tail v)) (fun _ => .literal true)
    first (uniform_true B Delta)
  have negativeProof : UniformDerivable B (fun v => insert (translate largeStage v (phi ⊓ psi) Fin.elim0 false) (Delta v)) := both
  have same (v : α → Nat) := exact_TranslationDual α 0 (phi ⊓ psi) largeStage v Fin.elim0 true
  simp only [Bool.not_true] at same
  apply uniform_cut Delta (fun v => translate largeStage v (phi ⊓ psi) Fin.elim0 true)
    (Paper16ID1InfinitaryRankTargetsV1.formulaSize (phi ⊓ psi) + 1)
    (fun v => translation_cut_bound (phi ⊓ psi) v Fin.elim0 true)
    (fun v => translation_parameters_base (phi ⊓ psi) v Fin.elim0 true)
  · exact uniform_weaken derived (by
      intro v x member
      dsimp [Delta, finiteSequent] at member ⊢
      simp only [Set.mem_insert_iff] at member ⊢
      tauto)
  · simpa only [same] using negativeProof

#print axioms uniform_conjunction_projection

end LogicLineages.PersistentMarking.Paper16ID1FiniteProjectionProofV1
