module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformPropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteNegativeConjunctionProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1FiniteBoundsTargetsV1
open Paper16ID1InfinitaryRankTargetsV1 Paper16ID1FiniteLogicalProofV1
open Paper16ID1UniformLogicalProofV1 Paper16ID1UniformPropositionalProofV1
open Paper16ID1UniformIdentityProofV1 Paper16ID1FiniteBoundsProofV1

theorem uniform_implication_join (B : Positive (Fin 1)) {α : Type}
    (Gamma : (α → Nat) → Set InfFormula) (phi psi : Formula α)
    (derived : UniformDerivable B (fun v => insert (translate largeStage v phi Fin.elim0 false)
      (insert (translate largeStage v psi Fin.elim0 true) (Gamma v)))) :
    UniformDerivable B (fun v => insert (translate largeStage v (phi.imp psi) Fin.elim0 true) (Gamma v)) :=
  uniform_disjunction_join Gamma _ _ (formulaSize phi + 1) (formulaSize psi + 1)
    (fun v => translation_cut_bound phi v Fin.elim0 false) (fun v => translation_cut_bound psi v Fin.elim0 true)
    (fun v => translation_parameters_base phi v Fin.elim0 false) (fun v => translation_parameters_base psi v Fin.elim0 true)
    (uniform_signed_identity B phi false) (uniform_signed_identity B psi true) derived

theorem uniform_negative_conjunction (B : Positive (Fin 1)) {α : Type}
    (Gamma : (α → Nat) → Set InfFormula) (phi psi : Formula α)
    (derived : UniformDerivable B (fun v => insert (translate largeStage v phi Fin.elim0 false)
      (insert (translate largeStage v psi Fin.elim0 false) (Gamma v)))) :
    UniformDerivable B (fun v => insert (translate largeStage v (phi ⊓ psi) Fin.elim0 false) (Gamma v)) := by
  let p := fun v : α → Nat => translate largeStage v phi Fin.elim0 false
  let q := fun v : α → Nat => translate largeStage v psi Fin.elim0 false
  let tail := fun v => InfFormula.disjunction (q v) (.literal false)
  have reversed : UniformDerivable B (fun v => insert (q v) (insert (p v) (Gamma v))) :=
    uniform_weaken derived (by
      intro v x member
      simp only [Set.mem_insert_iff] at member ⊢
      tauto)
  have lifted := uniform_disjunction (fun v => insert (p v) (Gamma v)) q (fun _ => .literal false) true
    (fun v => translation_parameters_base psi v Fin.elim0 false) reversed
  have prepared : UniformDerivable B (fun v => insert (p v) (insert (tail v) (Gamma v))) :=
    uniform_weaken lifted (by
      intro v x member
      simp only [Set.mem_insert_iff] at member ⊢
      tauto)
  have joined := uniform_disjunction_join Gamma p tail (formulaSize phi + 1) (formulaSize psi.not + 1)
    (fun v => translation_cut_bound phi v Fin.elim0 false) (fun v => translation_cut_bound psi.not v Fin.elim0 true)
    (fun v => translation_parameters_base phi v Fin.elim0 false) (fun v => translation_parameters_base psi.not v Fin.elim0 true)
    (uniform_signed_identity B phi false) (uniform_signed_identity B psi.not true) prepared
  exact uniform_conjunction Gamma (fun v => .disjunction (p v) (tail v)) (fun _ => .literal true)
    joined (uniform_true B Gamma)

#print axioms uniform_implication_join
#print axioms uniform_negative_conjunction

end LogicLineages.PersistentMarking.Paper16ID1FiniteNegativeConjunctionProofV1
