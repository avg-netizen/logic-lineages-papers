module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteSequentTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformLogicalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1UniformPropositionalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1FiniteBoundsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1
import Mathlib.Tactic.Tauto

public section
namespace LogicLineages.PersistentMarking.Paper16ID1FiniteLogicalProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators ID1Completion.InternalCalculus
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1FiniteBoundsTargetsV1 Paper16ID1FiniteSequentTargetsV1
open Paper16ID1UniformIdentityProofV1 Paper16ID1UniformLogicalProofV1
open Paper16ID1UniformPropositionalProofV1 Paper16ID1FiniteBoundsProofV1
open Paper16ID1InfinitaryTranslationProofV1 Paper16ID1InfinitaryRankTargetsV1

theorem negative_context_cons {α : Type} (phi : Formula α) (Gamma : List (Formula α)) (v : α → Nat) :
    negativeContext (phi :: Gamma) v = insert (translate largeStage v phi Fin.elim0 false) (negativeContext Gamma v) := by
  ext p
  change (∃ psi ∈ phi :: Gamma, translate largeStage v psi Fin.elim0 false = p) ↔ _
  simp only [List.mem_cons, Set.mem_insert_iff, negativeContext, Set.mem_setOf_eq]
  constructor
  · rintro ⟨psi, equal | member, same⟩
    · exact Or.inl (same.symm.trans (congrArg (fun q => translate largeStage v q Fin.elim0 false) equal))
    · exact Or.inr ⟨psi, member, same⟩
  · rintro (equal | ⟨psi, member, same⟩)
    · exact ⟨phi, Or.inl rfl, equal.symm⟩
    · exact ⟨psi, Or.inr member, same⟩

theorem uniform_signed_identity (B : Positive (Fin 1)) {α : Type} (phi : Formula α) (sign : Bool) :
    UniformDerivable B (fun v : α → Nat =>
      {translate largeStage v phi Fin.elim0 sign, dual (translate largeStage v phi Fin.elim0 sign)}) := by
  apply uniform_identity B phi id (fun _ => Fin.elim0)
  · intro v
    simp only [id_eq]
    cases sign
    · have same := exact_TranslationDual α 0 phi largeStage v Fin.elim0 false
      simp only [Bool.not_false] at same
      rw [same]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · exact Set.mem_insert _ _
  · intro v
    simp only [id_eq]
    cases sign
    · exact Set.mem_insert _ _
    · have same := exact_TranslationDual α 0 phi largeStage v Fin.elim0 true
      simp only [Bool.not_true] at same
      rw [same]
      exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

theorem uniform_hypothesis (B : Positive (Fin 1)) {α : Type} (Gamma : List (Formula α))
    (phi : Formula α) (member : phi ∈ Gamma) : UniformDerivable B (finiteSequent B Gamma phi) := by
  apply uniform_identity B phi id (fun _ => Fin.elim0)
  · intro v; exact Set.mem_insert _ _
  · intro v
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨phi, member, rfl⟩)

theorem uniform_weakening {B : Positive (Fin 1)} {α : Type} {Gamma Delta : List (Formula α)} {phi}
    (included : ∀ p, p ∈ Gamma → p ∈ Delta)
    (derived : UniformDerivable B (finiteSequent B Gamma phi)) : UniformDerivable B (finiteSequent B Delta phi) := by
  apply uniform_weaken derived
  intro v p member
  rcases member with equal | equal | ⟨psi, member, equal⟩
  · exact Or.inl equal
  · exact Or.inr (Or.inl equal)
  · exact Or.inr (Or.inr ⟨psi, included psi member, equal⟩)

theorem uniform_implication_introduction {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (phi psi : Formula α)
    (derived : UniformDerivable B (finiteSequent B (phi :: Gamma) psi)) :
    UniformDerivable B (finiteSequent B Gamma (phi.imp psi)) := by
  change UniformDerivable B (fun v => insert
    (.disjunction (translate largeStage v phi Fin.elim0 false) (translate largeStage v psi Fin.elim0 true))
    (contextSequent B Gamma v))
  apply uniform_disjunction_join (contextSequent B Gamma)
    (fun v => translate largeStage v phi Fin.elim0 false)
    (fun v => translate largeStage v psi Fin.elim0 true) (formulaSize phi + 1) (formulaSize psi + 1)
    (fun v => translation_cut_bound phi v Fin.elim0 false)
    (fun v => translation_cut_bound psi v Fin.elim0 true)
    (fun v => translation_parameters_base phi v Fin.elim0 false)
    (fun v => translation_parameters_base psi v Fin.elim0 true)
    (uniform_signed_identity B phi false) (uniform_signed_identity B psi true)
  exact uniform_weaken derived (by
    intro v p member
    dsimp [finiteSequent, contextSequent] at member ⊢
    rw [negative_context_cons] at member
    simp only [Set.mem_insert_iff] at member ⊢
    tauto)

theorem uniform_implication_elimination {B : Positive (Fin 1)} {α : Type}
    (Gamma : List (Formula α)) (phi psi : Formula α)
    (implication : UniformDerivable B (finiteSequent B Gamma (phi.imp psi)))
    (argument : UniformDerivable B (finiteSequent B Gamma phi)) :
    UniformDerivable B (finiteSequent B Gamma psi) := by
  let Delta := finiteSequent B Gamma psi
  apply uniform_cut Delta (fun v => translate largeStage v (phi.imp psi) Fin.elim0 true)
    (formulaSize (phi.imp psi) + 1)
    (fun v => translation_cut_bound (phi.imp psi) v Fin.elim0 true)
    (fun v => translation_parameters_base (phi.imp psi) v Fin.elim0 true)
  · exact uniform_weaken implication (by
      intro v p member
      dsimp [Delta, finiteSequent] at member ⊢
      simp only [Set.mem_insert_iff] at member ⊢
      tauto)
  · have first : UniformDerivable B (fun v => insert (translate largeStage v phi Fin.elim0 true) (Delta v)) :=
      uniform_weaken argument (by
        intro v p member
        dsimp [Delta, finiteSequent] at member ⊢
        simp only [Set.mem_insert_iff] at member ⊢
        tauto)
    have second : UniformDerivable B (fun v => insert (translate largeStage v psi Fin.elim0 false) (Delta v)) := by
      apply uniform_identity B psi id (fun _ => Fin.elim0)
      · intro v; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · intro v; exact Set.mem_insert _ _
    have combined := uniform_conjunction Delta
      (fun v => translate largeStage v phi Fin.elim0 true)
      (fun v => translate largeStage v psi Fin.elim0 false) first second
    have same (v : α → Nat) := exact_TranslationDual α 0 (phi.imp psi) largeStage v Fin.elim0 true
    simp only [Bool.not_true] at same
    have prepared : UniformDerivable B (fun v => insert (translate largeStage v (phi.imp psi) Fin.elim0 false) (Delta v)) := combined
    simpa only [same] using prepared

#print axioms uniform_hypothesis
#print axioms uniform_weakening
#print axioms uniform_implication_introduction
#print axioms uniform_implication_elimination

end LogicLineages.PersistentMarking.Paper16ID1FiniteLogicalProofV1
