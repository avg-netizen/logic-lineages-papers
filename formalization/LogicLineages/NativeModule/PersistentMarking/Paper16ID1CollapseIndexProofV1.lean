module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1CollapseIndexTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1ControlledArithmeticProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16ID1TautologyHeightProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16PohlersOperatorProofV1
import Mathlib.Tactic.NormNum

public section
namespace LogicLineages.PersistentMarking.Paper16ID1CollapseIndexProofV1

open Paper16ID1CollapseIndexTargetsV1 Paper16PohlersOperatorTargetsV1 Paper16PohlersHullTargetsV1
open Paper16ID1ControlledArithmeticProofV1 Paper16ID1TautologyHeightProofV1
open Paper16PohlersOperatorProofV1
open Ordinal
open scoped Ordinal

theorem exact_CollapseIndexStep : CollapseIndexStep := by
  intro g b c below
  have first : collapseIndex g c < collapseIndex g b :=
    (add_lt_add_iff_left g).mpr ((opow_lt_opow_iff_right one_lt_omega0).mpr below)
  refine ⟨first, ?_⟩
  let x : Ordinal.{0} := ω ^ c
  have positive : 0 < x := opow_pos _ omega0_pos
  have oneBound : (1 : Ordinal.{0}) ≤ x := Order.one_le_iff_ne_zero.mpr (ne_of_gt positive)
  have three : (3 : Ordinal.{0}) = 1 + 1 + 1 := by norm_num
  have finiteBound : x + x + x < ω ^ b := by
    calc
      x + x + x = x * 3 := by rw [three, mul_add, mul_add, mul_one]
      _ < x * ω := (isNormal_mul_right positive).strictMono (natCast_lt_omega0 3)
      _ = ω ^ (c + 1) := by dsimp [x]; rw [opow_add, opow_one]
      _ ≤ ω ^ b := (opow_le_opow_iff_right one_lt_omega0).mpr (Order.succ_le_iff.mpr below)
  have doubled : x + 1 + x ≤ x + x + x :=
    add_le_add_left ((add_le_add_iff_left x).mpr oneBound) x
  change g + x + 1 + x < g + ω ^ b
  calc
    g + x + 1 + x = g + (x + 1 + x) := by simp only [add_assoc]
    _ ≤ g + (x + x + x) := (add_le_add_iff_left g).mpr doubled
    _ < g + ω ^ b := (add_lt_add_iff_left g).mpr finiteBound

theorem source_le_extended (g b : Ordinal.{0}) : g ≤ extendedIndex g b := by
  calc
    g ≤ collapseIndex g b := by
      simpa only [add_zero, collapseIndex] using (add_le_add_iff_left g).mpr (zero_le : (0 : Ordinal.{0}) ≤ ω ^ b)
    _ ≤ extendedIndex g b := (Order.lt_succ_of_le le_rfl).le

theorem exact_ExtendedIndexControl : ExtendedIndexControl := by
  intro g b hg hb
  have arithmetic := exact_SourceOperatorArithmetic (Ordinal.omega 1) g
  have power := arithmetic.omegaPower ∅ b hb
  have indexMem : collapseIndex g b ∈ sourceOperator (Ordinal.omega 1) g ∅ := arithmetic.add ∅ g hg _ power
  have extendedMem : extendedIndex g b ∈ sourceOperator (Ordinal.omega 1) g ∅ :=
    arithmetic.add ∅ _ indexMem 1 (by simpa only [Nat.cast_one] using natural_member arithmetic ∅ 1)
  have inclusion := exact_SourceOperatorIndexMonotone (Ordinal.omega 1) ∅ (source_le_extended g b)
  have closed := (exact_SeededSourceClosure (Ordinal.omega 1) (extendedIndex g b)
    (fun c _ => sourceCollapse (Ordinal.omega 1) c) ∅).1
  exact ⟨inclusion extendedMem, closed.2.2.2 (collapseIndex g b) (inclusion indexMem) (Order.lt_succ_of_le le_rfl)⟩

#print axioms exact_CollapseIndexStep
#print axioms exact_ExtendedIndexControl

end LogicLineages.PersistentMarking.Paper16ID1CollapseIndexProofV1
