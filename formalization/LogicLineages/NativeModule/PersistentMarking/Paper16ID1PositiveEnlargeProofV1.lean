module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveMonotonicityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1PositiveControlProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ArithmeticTruthProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledTranslationIdentityProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledStructuralProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryTranslationProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1PositiveEnlargeProofV1

open LogicLineages.OrdinalComparison.TerminationOrdering
open PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1
open Paper16ID1TautologyHeightTargetsV1 Paper16ID1TranslationShapeTargetsV1 Paper16ID1InfinitaryRankTargetsV1
open Paper16ID1PositiveControlProofV1 Paper16ID1ArithmeticTruthProofV1
open Paper16ID1ControlledTranslationIdentityProofV1 Paper16ID1ControlledStructuralProofV1
open Paper16ID1ControlledBaseProofV1 Paper16ID1InfinitaryTranslationProofV1

theorem enlarge_height {B H rho alpha beta Gamma} (laws : SkolemLaws H)
    (height : beta ∈ H ∅) (below : alpha ≤ beta) (derived : ControlledDerivation B H rho alpha Gamma) :
    ControlledDerivation B H rho beta Gamma :=
  exact_ControlledStructural B H H laws (fun _ => Set.Subset.rfl) rho rho alpha beta Gamma Gamma
    derived le_rfl below Set.Subset.rfl (global_member laws height _)

theorem arithmetic_identity (B : Positive (Fin 1)) (H : OrdinalOperator)
    (laws : SkolemLaws H) (arithmetic : ArithmeticHullLaws H) (rho eta : Ordinal.{0})
    (etaMember : eta ∈ H ∅) {α : Type} (phi : OrdinaryArithmetic.Formula α) (v : α → Nat)
    (sign : Bool) (Gamma : Set InfFormula) :
    ControlledDerivation B H rho (eta + ((2 * formulaSize (arithmeticEmbedding.onFormula phi) : Nat) : Ordinal.{0}))
      (insert (dual (translate 0 v (arithmeticEmbedding.onFormula phi) Fin.elim0 sign))
        (insert (translate 0 v (arithmeticEmbedding.onFormula phi) Fin.elim0 sign) Gamma)) := by
  let f := arithmeticEmbedding.onFormula phi
  have free : hasPredicate f = false := arithmetic_hasPredicate phi
  have numeric : tautologyHeight 0 f = ((2 * formulaSize f : Nat) : Ordinal.{0}) := by
    simp only [tautologyHeight, tautologyBase, free, Bool.false_eq_true, if_false, zero_add]
  have positive : translate 0 v f Fin.elim0 true ∈
      insert (dual (translate 0 v f Fin.elim0 sign)) (insert (translate 0 v f Fin.elim0 sign) Gamma) := by
    cases sign
    · have same := exact_TranslationDual α 0 f 0 v Fin.elim0 false
      simp only [Bool.not_false] at same
      rw [same]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have negative : translate 0 v f Fin.elim0 false ∈
      insert (dual (translate 0 v f Fin.elim0 sign)) (insert (translate 0 v f Fin.elim0 sign) Gamma) := by
    cases sign
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · have same := exact_TranslationDual α 0 f 0 v Fin.elim0 true
      simp only [Bool.not_true] at same
      rw [same]
      exact Set.mem_insert _ _
  have derived := exact_ControlledTranslationIdentity B H laws arithmetic 0 α 0 f v Fin.elim0 _ positive negative
  rw [numeric] at derived
  have below : ((2 * formulaSize f : Nat) : Ordinal.{0}) ≤ eta + ((2 * formulaSize f : Nat) : Ordinal.{0}) := by
    simpa only [zero_add] using add_le_add_left (zero_le : (0 : Ordinal.{0}) ≤ eta) ((2 * formulaSize f : Nat) : Ordinal.{0})
  exact exact_ControlledStructural B H H laws (fun _ => Set.Subset.rfl) 0 rho _ _ _ _ derived zero_le below Set.Subset.rfl
    (global_member laws (finite_member arithmetic etaMember (2 * formulaSize f)) _)

#print axioms arithmetic_identity

end LogicLineages.PersistentMarking.Paper16ID1PositiveEnlargeProofV1
