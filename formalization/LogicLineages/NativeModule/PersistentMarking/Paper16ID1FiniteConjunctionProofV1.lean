module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformPropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteConjunctionProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1FiniteSequentTargetsV1
open Paper16ID1ControlledDerivationTargetsV1
open Paper16ID1FiniteLogicalProofV1 Paper16ID1UniformLogicalProofV1
open Paper16ID1UniformPropositionalProofV1 Paper16ID1UniformIdentityProofV1 Paper16ID1FiniteBoundsProofV1

theorem uniform_conjunction_introduction {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (phi psi : Formula α)
    (left : UniformDerivable B (finiteSequent B Gamma phi))
    (right : UniformDerivable B (finiteSequent B Gamma psi)) :
    UniformDerivable B (finiteSequent B Gamma (phi ⊓ psi)) := by
  let Delta := contextSequent B Gamma
  let p := fun v : α → Nat => translate largeStage v phi Fin.elim0 true
  let q := fun v : α → Nat => translate largeStage v psi Fin.elim0 true
  have truth := uniform_true B Delta
  have inner := uniform_conjunction Delta q (fun _ => .literal true) right truth
  have both := uniform_conjunction Delta p (fun v => .conjunction (q v) (.literal true)) left inner
  have params (v : α → Nat) : parameters (.conjunction (p v) (.conjunction (q v) (.literal true))) ⊆ baseOperator ∅ :=
    Set.union_subset (translation_parameters_base phi v Fin.elim0 true)
      (Set.union_subset (translation_parameters_base psi v Fin.elim0 true) (Set.empty_subset _))
  exact uniform_disjunction Delta (fun v => .conjunction (p v) (.conjunction (q v) (.literal true)))
    (fun _ => .literal false) true params both

theorem uniform_explosion {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (phi : Formula α)
    (derived : UniformDerivable B (finiteSequent B Gamma ⊥)) :
    UniformDerivable B (finiteSequent B Gamma phi) :=
  uniform_weaken (uniform_false_elimination (contextSequent B Gamma) derived)
    (fun _ => Set.subset_insert _ _)

theorem uniform_classical {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (phi : Formula α)
    (derived : UniformDerivable B (finiteSequent B (phi.not :: Gamma) ⊥)) :
    UniformDerivable B (finiteSequent B Gamma phi) := by
  have clean := uniform_false_elimination (contextSequent B (phi.not :: Gamma)) derived
  have prepared : UniformDerivable B (fun v => insert (translate largeStage v phi.not Fin.elim0 false)
      (contextSequent B Gamma v)) := uniform_weaken clean (by
    intro v p member
    dsimp [contextSequent] at member ⊢
    rw [negative_context_cons] at member
    simp only [Set.mem_insert_iff] at member ⊢
    tauto)
  exact uniform_conjunctive_inversion (contextSequent B Gamma)
    (fun v => translate largeStage v phi.not Fin.elim0 false) (fun _ => rfl)
    (fun _ => ⟨true⟩) (fun v => translation_parameters_base phi.not v Fin.elim0 false) prepared

#print axioms uniform_conjunction_introduction
#print axioms uniform_explosion
#print axioms uniform_classical

end LogicLineages.PersistentMarking.Paper16ID1FiniteConjunctionProofV1
