module

public import LogicLineages.NativeModule.PersistentMarking.Paper16ID1InfinitaryRankTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16ID1InfinitaryRankProofV1

open FirstOrder Language
open LogicLineages.OrdinalComparison.TerminationOrdering.PositiveArithmeticOperators
open Paper16ID1InfinitaryFormulaTargetsV1 Paper16ID1InfinitaryTranslationTargetsV1
open Paper16ID1InfinitaryRankTargetsV1
open Ordinal
open scoped Ordinal

theorem exact_TranslationRank : TranslationRank := by
  intro alpha n phi
  induction phi with
  | falsum => intro a v xs positive; cases positive <;> exact zero_le
  | equal t u => intro a v xs positive; exact zero_le
  | rel R ts => intro a v xs positive; cases R; exact le_of_eq (add_zero _).symm
  | imp p q ihp ihq =>
    intro a v xs positive
    have left (sign : Bool) : rank (translate a v p xs sign) ≤
        ω * a + ((formulaSize p + formulaSize q : Nat) : Ordinal.{0}) := by
      refine (ihp a v xs sign).trans (add_le_add_right ?_ _)
      exact_mod_cast (Nat.le_add_right (formulaSize p) (formulaSize q))
    have right (sign : Bool) : rank (translate a v q xs sign) ≤
        ω * a + ((formulaSize p + formulaSize q : Nat) : Ordinal.{0}) := by
      refine (ihq a v xs sign).trans (add_le_add_right ?_ _)
      exact_mod_cast (Nat.le_add_left (formulaSize q) (formulaSize p))
    cases positive
    · simpa only [translate, rank, formulaSize, Nat.cast_add, Nat.cast_one, add_assoc] using
        add_le_add_left (max_le (left true) (right false)) 1
    · simpa only [translate, rank, formulaSize, Nat.cast_add, Nat.cast_one, add_assoc] using
        add_le_add_left (max_le (left false) (right true)) 1
  | all p ih =>
    intro a v xs positive
    cases positive
    · simpa only [translate, rank, formulaSize, Nat.cast_add, Nat.cast_one, add_assoc] using
        add_le_add_left (Ordinal.iSup_le (fun m => ih a v (Fin.snoc xs m) false)) 1
    · simpa only [translate, rank, formulaSize, Nat.cast_add, Nat.cast_one, add_assoc] using
        add_le_add_left (Ordinal.iSup_le (fun m => ih a v (Fin.snoc xs m) true)) 1

theorem exact_LowerStageTranslationRank : LowerStageTranslationRank := by
  intro alpha n phi a b v xs positive below
  calc
    rank (translate b v phi xs positive) ≤ ω * b + (formulaSize phi : Ordinal.{0}) :=
      exact_TranslationRank alpha n phi b v xs positive
    _ < ω * b + ω := (add_lt_add_iff_left (ω * b)).2 (natCast_lt_omega0 (formulaSize phi))
    _ = ω * (b + 1) := by rw [mul_add, mul_one]
    _ ≤ ω * a := mul_le_mul_right (Order.succ_le_iff.mpr below) _

#print axioms exact_TranslationRank
#print axioms exact_LowerStageTranslationRank

end LogicLineages.PersistentMarking.Paper16ID1InfinitaryRankProofV1
