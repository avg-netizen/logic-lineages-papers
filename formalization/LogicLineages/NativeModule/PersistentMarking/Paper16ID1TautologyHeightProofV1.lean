module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TranslationShapeProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledBaseProofV1
import Lean.Elab.Tactic.Omega

public section
namespace LogicLineages.PersistentMarking.Paper16ID1TautologyHeightProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1TranslationShapeTargetsV1 Paper16ID1InfinitaryRankTargetsV1
open Paper16ID1ControlledDerivationTargetsV1 Paper16ID1ControlledArithmeticTargetsV1
open Paper16ID1TautologyHeightTargetsV1 Paper16ID1TranslationShapeProofV1
open Paper16ID1ControlledBaseProofV1
open Ordinal
open scoped Ordinal

theorem natural_member {H : OrdinalOperator} (arithmetic : ArithmeticHullLaws H)
    (X : Set Ordinal.{0}) (n : Nat) : (n : Ordinal.{0}) ∈ H X := by
  induction n with
  | zero => exact arithmetic.zero X
  | succ n ih =>
    have one : (1 : Ordinal.{0}) ∈ H X := by simpa only [opow_zero] using arithmetic.omegaPower X 0 (arithmetic.zero X)
    simpa only [Nat.cast_add, Nat.cast_one] using arithmetic.add X n ih 1 one

theorem exact_TautologyHeightMember : TautologyHeightMember := by
  intro H laws arithmetic alpha n phi a v xs positive Gamma member
  have baseMem : tautologyBase a phi ∈ H (sequentParameters Gamma) := by
    by_cases pred : hasPredicate phi = true
    · have parameter : a ∈ parameters (translate a v phi xs positive) := by
        rw [exact_TranslationParameters, pred]; simp
      have aMem := laws.extensive (sequentParameters Gamma) ⟨translate a v phi xs positive, member, parameter⟩
      simpa only [tautologyBase, pred, if_true] using arithmetic.omegaPower _ (a + 1)
        (arithmetic.add _ a aMem 1 (by simpa only [Nat.cast_one] using natural_member arithmetic _ 1))
    · simpa [tautologyBase, pred] using arithmetic.zero (sequentParameters Gamma)
  exact arithmetic.add _ _ baseMem _ (natural_member arithmetic _ (2 * formulaSize phi))

theorem height_step (a : Ordinal.{0}) (small large : Bool) (s t : Nat)
    (pred : small = true → large = true) (size : s < t) :
    ((if small then ω ^ (a + 1) else 0) + ((2 * s : Nat) : Ordinal.{0})) + 1 <
      (if large then ω ^ (a + 1) else 0) + ((2 * t : Nat) : Ordinal.{0}) := by
  have bases : (if small then ω ^ (a + 1) else 0) ≤ (if large then ω ^ (a + 1) else 0) := by
    cases small <;> cases large <;> simp_all
  calc
    _ ≤ ((if large then ω ^ (a + 1) else 0) + ((2 * s : Nat) : Ordinal.{0})) + 1 :=
      add_le_add_left (add_le_add_left bases _) _
    _ = (if large then ω ^ (a + 1) else 0) + ((2 * s + 1 : Nat) : Ordinal.{0}) := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]
    _ < _ := (add_lt_add_iff_left _).mpr (by exact_mod_cast (show 2 * s + 1 < 2 * t by omega))

theorem exact_StageBodyHeightStep : StageBodyHeightStep := by
  intro alpha n phi a b below
  have omegaBound : ω ≤ ω ^ (a + 1) := by
    calc
      ω = ω ^ 1 := (opow_one _).symm
      _ ≤ ω ^ (a + 1) := (opow_le_opow_iff_right one_lt_omega0).mpr
        (by simpa only [zero_add] using add_le_add_left (zero_le : (0 : Ordinal.{0}) ≤ a) (1 : Ordinal.{0}))
  have baseLt : tautologyBase b phi < ω ^ (a + 1) := by
    unfold tautologyBase
    split
    · exact (opow_lt_opow_iff_right one_lt_omega0).mpr
        ((Order.succ_le_iff.mpr below).trans_lt (Order.lt_succ_of_le le_rfl))
    · exact omega0_pos.trans_le omegaBound
  have finiteLt : ((2 * formulaSize phi + 1 : Nat) : Ordinal.{0}) < ω ^ (a + 1) :=
    (natCast_lt_omega0 _).trans_le omegaBound
  simpa only [tautologyHeight, Nat.cast_add, Nat.cast_one, add_assoc] using
    (isPrincipal_add_omega0_opow (a + 1)) baseLt finiteLt

#print axioms exact_TautologyHeightMember
#print axioms exact_StageBodyHeightStep

end LogicLineages.PersistentMarking.Paper16ID1TautologyHeightProofV1
