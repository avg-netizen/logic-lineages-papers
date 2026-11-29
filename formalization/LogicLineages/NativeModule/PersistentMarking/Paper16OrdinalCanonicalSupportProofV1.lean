module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalCanonicalSupportTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportAdditionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportVeblenProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalSourcesProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalCanonicalSupportProofV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalNormalSupportTargetsV1 Paper16OrdinalNormalSupportProofV1
open Paper16OrdinalNormalSupportAdditionProofV1 Paper16OrdinalNormalSupportVeblenProofV1
open Paper16OrdinalHullCriticalSourcesProofV1 Paper16OrdinalCanonicalSupportTargetsV1

private theorem supportPower (a : O) : normalSupport (ω ^ a) = normalSupport a := by
  rcases (right_le_opow a one_lt_omega0).lt_or_eq with smaller | equal
  · exact exact_NormalSupportOmegaPower a smaller
  · rw [← equal]

private theorem supportVeblen (x y : O) (hx : x < veblen x y)
    (hy : y < veblen x y) :
    normalSupport (veblen x y) = normalSupport x ∪ normalSupport y := by
  classical
  have critical : veblen x y ∉ Set.range gamma := by
    intro h
    rcases exact_StrongCriticalVeblenFactors (veblen x y) h x y rfl with first | second
    · exact hx.ne first
    · exact hy.ne second
  by_cases zeroIndex : x = 0
  · subst x
    rw [veblen_zero_apply, supportPower, exact_NormalSupportZero, Finset.empty_union]
  have fixed : ω ^ veblen x y = veblen x y := by
    simpa only [veblen_zero_apply] using
      (veblen_veblen_of_lt (pos_iff_ne_zero.mpr zeroIndex) y)
  have first := invVeblen₁_veblen hy
  have second := invVeblen₂_veblen zeroIndex hy
  rw [normalSupport]
  simp only [if_neg veblen_pos.ne', if_neg critical, if_pos fixed,
    first, second, dif_pos hx, dif_pos hy]

theorem exact_CanonicalSupportLaws : CanonicalSupportLaws := by
  classical
  refine ⟨exact_NormalSupportZero, exact_NormalSupportCriticalRoot, supportVeblen, ?_⟩
  intro a
  simpa only [supportPower] using exact_NormalSupportCnf a

private theorem recurrencePower (F : O → Finset O) (laws : ComponentRecurrences F)
    (a : O) : F (ω ^ a) = F a := by
  rcases (right_le_opow a one_lt_omega0).lt_or_eq with smaller | equal
  · have positive : (0 : O) < ω ^ a := opow_pos a (zero_lt_one.trans one_lt_omega0)
    have value := laws.2.2.1 0 a
      (by simpa only [veblen_zero_apply] using positive)
      (by simpa only [veblen_zero_apply] using smaller)
    simpa only [veblen_zero_apply, laws.1, Finset.empty_union] using value
  · rw [← equal]

theorem exact_CanonicalSupportUniqueness : CanonicalSupportUniqueness := by
  classical
  intro F laws
  funext a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases zero : a = 0
    · subst a
      exact laws.1.trans exact_NormalSupportZero.symm
    by_cases critical : a ∈ Set.range gamma
    · exact (laws.2.1 a critical).trans (exact_NormalSupportCriticalRoot a critical).symm
    by_cases fixed : ω ^ a = a
    · have first : invVeblen₁ a < a := invVeblen₁_lt_iff.mpr ⟨zero, critical⟩
      have second : invVeblen₂ a < a := by simpa only [fixed] using invVeblen₂_lt a
      have value : veblen (invVeblen₁ a) (invVeblen₂ a) = a := by
        simpa only [fixed] using veblen_invVeblen₁_invVeblen₂ a
      have fEquation := laws.2.2.1 (invVeblen₁ a) (invVeblen₂ a)
        (by simpa only [value] using first) (by simpa only [value] using second)
      have sEquation := supportVeblen (invVeblen₁ a) (invVeblen₂ a)
        (by simpa only [value] using first) (by simpa only [value] using second)
      rw [value, ih _ first, ih _ second] at fEquation
      rw [value] at sEquation
      exact fEquation.trans sEquation.symm
    · have logSmaller : log ω a < a := by
        apply lt_of_le_of_ne (log_le_self ω a)
        intro equal
        apply fixed
        apply le_antisymm
        · simpa only [equal] using opow_log_le_self ω zero
        · exact right_le_opow a one_lt_omega0
      rw [laws.2.2.2 a, exact_NormalSupportCnf a]
      apply Finset.biUnion_congr rfl
      intro p hp
      rw [recurrencePower F laws]
      exact ih p.1 ((CNF.fst_le_log (List.mem_toFinset.mp hp)).trans_lt logSmaller)

#print axioms exact_CanonicalSupportLaws
#print axioms exact_CanonicalSupportUniqueness

end LogicLineages.PersistentMarking.Paper16OrdinalCanonicalSupportProofV1
