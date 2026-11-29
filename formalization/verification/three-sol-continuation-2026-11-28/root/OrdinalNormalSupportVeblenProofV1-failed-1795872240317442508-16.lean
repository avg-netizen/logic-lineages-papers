module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportVeblenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormalSupportProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalSourcesProofV1

/-! Frozen target SHA-256
13a557c000bbd305ff949872e663c7cab02179bb0f9cfa0ad40d569b2bbe6775. -/

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportVeblenProofV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalNormalSupportTargetsV1
open Paper16OrdinalNormalSupportProofV1
open Paper16OrdinalHullCriticalSourcesProofV1
open Paper16OrdinalNormalSupportVeblenTargetsV1

theorem exact_NormalSupportOmegaPower : NormalSupportOmegaPower := by
  classical
  intro a smaller
  have positive : (0 : O) < ω ^ a := opow_pos a (zero_lt_one.trans one_lt_omega0)
  have nonzero : (ω ^ a : O) ≠ 0 := positive.ne'
  have notCritical : (ω ^ a : O) ∉ Set.range gamma := by
    intro critical
    rcases exact_StrongCriticalVeblenFactors (ω ^ a) critical 0 a
      (by simp only [veblen_zero_apply]) with zero | equal
    · exact nonzero zero.symm
    · exact smaller.ne equal
  have notFixed : (ω ^ (ω ^ a) : O) ≠ ω ^ a := by
    intro fixed
    have equal : (ω ^ a : O) = a := (opow_right_inj one_lt_omega0).mp fixed
    exact smaller.ne' equal
  have cnf : CNF ω (ω ^ a) = [(a, (1 : O))] := by
    simpa only [mul_one, add_zero, CNF.zero_right] using
      (CNF.opow_mul_add (b := ω) (e := a) (x := 1) (y := 0)
        one_lt_omega0 one_ne_zero one_lt_omega0 positive)
  rw [normalSupport]
  simp [nonzero, notCritical, notFixed, cnf, smaller]

theorem exact_NormalSupportVeblen : NormalSupportVeblen := by
  classical
  intro x y g member
  by_cases critical : veblen x y ∈ Set.range gamma
  · rcases exact_StrongCriticalVeblenFactors (veblen x y) critical x y rfl with first | second
    · exact Finset.mem_union.mpr (Or.inl (first.symm ▸ member))
    · exact Finset.mem_union.mpr (Or.inr (second.symm ▸ member))
  by_cases same : y = veblen x y
  · exact Finset.mem_union.mpr (Or.inr (same.symm ▸ member))
  have smaller : y < veblen x y :=
    (lt_or_eq_of_le (right_le_veblen x y)).resolve_right same
  by_cases zeroIndex : x = 0
  · subst x
    have powerSmaller : y < ω ^ y := by
      simpa only [veblen_zero_apply] using smaller
    have supported : g ∈ normalSupport y := by
      simpa only [veblen_zero_apply, exact_NormalSupportOmegaPower y powerSmaller] using member
    exact Finset.mem_union.mpr (Or.inr supported)
  have fixed : ω ^ veblen x y = veblen x y := by
    simpa only [veblen_zero_apply] using
      (veblen_veblen_of_lt (pos_iff_ne_zero.mpr zeroIndex) y)
  have nonzero : veblen x y ≠ 0 := veblen_pos.ne'
  have first : invVeblen₁ (veblen x y) = x := invVeblen₁_veblen smaller
  have second : invVeblen₂ (veblen x y) = y := invVeblen₂_veblen zeroIndex smaller
  have firstLt : invVeblen₁ (veblen x y) < veblen x y :=
    invVeblen₁_lt_iff.mpr ⟨nonzero, critical⟩
  have secondLt : invVeblen₂ (veblen x y) < veblen x y := by
    simpa only [second] using smaller
  have equation : normalSupport (veblen x y) = normalSupport x ∪ normalSupport y := by
    rw [normalSupport]
    simp only [if_neg nonzero, if_neg critical, if_pos fixed,
      dif_pos firstLt, dif_pos secondLt, first, second]
  simpa only [equation] using member

#print axioms exact_NormalSupportOmegaPower
#print axioms exact_NormalSupportVeblen

end LogicLineages.PersistentMarking.Paper16OrdinalNormalSupportVeblenProofV1
