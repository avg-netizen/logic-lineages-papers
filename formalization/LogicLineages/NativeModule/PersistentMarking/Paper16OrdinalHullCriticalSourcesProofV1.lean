module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalSourcesTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullProofV1
import Mathlib.SetTheory.Ordinal.Principal

/-! Frozen target SHA-256
10e76073f883bd3ed407ddaee5c36eae1ae39e015f0f6d21feb73adc57d44cee. -/

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullCriticalSourcesProofV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullProofV1
open Paper16OrdinalHullCriticalSourcesTargetsV1

theorem exact_StrongCriticalAdditionFactors : StrongCriticalAdditionFactors := by
  intro g critical x y equal
  obtain ⟨i, rfl⟩ := critical
  by_cases hx : x = gamma i
  · exact Or.inl hx
  by_cases hy : y = gamma i
  · exact Or.inr hy
  have hxl : x < gamma i :=
    (lt_or_eq_of_le (equal ▸ (le_self_add : x ≤ x + y))).resolve_right hx
  have hyl : y < gamma i :=
    (lt_or_eq_of_le (equal ▸ (le_add_self : y ≤ x + y))).resolve_right hy
  obtain ⟨e, power⟩ := veblen_mem_range_opow (gamma i) 0
  simp only [veblen_gamma_zero] at power
  have principal : IsPrincipal (· + ·) (gamma i) := by
    rw [← power]
    exact isPrincipal_add_omega0_opow e
  exact False.elim ((ne_of_lt (principal hxl hyl)) equal)

theorem exact_StrongCriticalVeblenFactors : StrongCriticalVeblenFactors := by
  intro g critical x y equal
  obtain ⟨i, rfl⟩ := critical
  by_cases hx : x = gamma i
  · exact Or.inl hx
  by_cases hy : y = gamma i
  · exact Or.inr hy
  have hxl : x < gamma i :=
    (lt_or_eq_of_le (equal ▸ left_le_veblen x y)).resolve_right hx
  have hyl : y < gamma i :=
    (lt_or_eq_of_le (equal ▸ right_le_veblen x y)).resolve_right hy
  have smaller : veblen x y < veblen (gamma i) 0 :=
    veblen_lt_veblen_iff.mpr (Or.inr (Or.inl
      ⟨hxl, by simpa only [veblen_gamma_zero] using hyl⟩))
  have smaller' : veblen x y < gamma i := by
    simpa only [veblen_gamma_zero] using smaller
  exact False.elim ((ne_of_lt smaller') equal)

theorem exact_HullStrongCriticalSources : HullStrongCriticalSources := by
  intro Omega a previous g critical
  constructor
  · intro member
    have stages : ∀ n : Nat, ∀ g : O,
        g ∈ hullStage Omega a previous n → g ∈ Set.range gamma →
        g = Omega ∨ ∃ b : O, b ∈ hull Omega a previous ∧
          ∃ h : b < a, previous b h = g := by
      intro n
      induction n with
      | zero =>
        intro g member critical
        simp only [hullStage, Set.mem_insert_iff, Set.mem_singleton_iff] at member
        rcases member with rfl | equal
        · obtain ⟨i, impossible⟩ := critical
          exact False.elim ((gamma_ne_zero : gamma i ≠ 0) impossible)
        · exact Or.inl equal
      | succ n ih =>
        intro g member critical
        rcases member with old | added | formed | earlier
        · exact ih g old critical
        · obtain ⟨x, hx, y, hy, equal⟩ := added
          rcases exact_StrongCriticalAdditionFactors g critical x y equal with hxg | hyg
          · exact ih g (hxg ▸ hx) critical
          · exact ih g (hyg ▸ hy) critical
        · obtain ⟨x, hx, y, hy, equal⟩ := formed
          rcases exact_StrongCriticalVeblenFactors g critical x y equal with hxg | hyg
          · exact ih g (hxg ▸ hx) critical
          · exact ih g (hyg ▸ hy) critical
        · obtain ⟨b, hb, value⟩ := earlier
          by_cases smaller : b < a
          · refine Or.inr ⟨b, Set.mem_iUnion.mpr ⟨n, hb⟩, smaller, ?_⟩
            simpa only [earlierValue, dif_pos smaller] using value
          · have zero : (0 : O) = g := by
              simpa only [earlierValue, dif_neg smaller] using value
            obtain ⟨i, gi⟩ := critical
            exact False.elim ((gamma_ne_zero : gamma i ≠ 0) (gi.trans zero.symm))
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp member
    exact stages n g hn critical
  · intro source
    have closed := exact_HullClosure Omega a previous
    rcases source with rfl | ⟨b, hb, smaller, value⟩
    · exact closed.2.1
    · rw [← value]
      exact closed.2.2.2.2 b hb smaller

#print axioms exact_StrongCriticalAdditionFactors
#print axioms exact_StrongCriticalVeblenFactors
#print axioms exact_HullStrongCriticalSources

end LogicLineages.PersistentMarking.Paper16OrdinalHullCriticalSourcesProofV1
