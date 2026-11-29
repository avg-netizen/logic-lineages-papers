module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullMissingProofV1
import Mathlib.SetTheory.Ordinal.Principal

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1

open Ordinal
open scoped Ordinal Cardinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullMissingTargetsV1
open Paper16OrdinalHullMissingProofV1 Paper16OrdinalOmegaCriticalTargetsV1

theorem exact_CountableOrdinalPrefix : CountableOrdinalPrefix := by
  intro b hb
  apply Cardinal.le_aleph0_iff_set_countable.mp
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
  exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp hb)

private theorem seedMonotone (S : Set O) : Monotone (seedStage S) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact Or.inl hx

private theorem seedCountable (S : Set O) (hS : S.Countable) :
    (seedClosure S).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact hS.insert 0
  | succ n ih => exact ih.union ((ih.image2 ih (· + ·)).union (ih.image2 ih veblen))

private theorem seedContains (S : Set O) : insert 0 S ⊆ seedClosure S := by
  intro x hx
  exact Set.mem_iUnion.mpr ⟨0, hx⟩

private theorem seedAdd (S : Set O) :
    ∀ x ∈ seedClosure S, ∀ y ∈ seedClosure S, x + y ∈ seedClosure S := by
  intro x hx y hy
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr (Or.inl
    ⟨x, seedMonotone S (Nat.le_max_left m n) hm,
     y, seedMonotone S (Nat.le_max_right m n) hn, rfl⟩)⟩

private theorem seedVeblen (S : Set O) :
    ∀ x ∈ seedClosure S, ∀ y ∈ seedClosure S, veblen x y ∈ seedClosure S := by
  intro x hx y hy
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
  exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr (Or.inr
    ⟨x, seedMonotone S (Nat.le_max_left m n) hm,
     y, seedMonotone S (Nat.le_max_right m n) hn, rfl⟩)⟩

theorem exact_CriticalClosureMissing : CriticalClosureMissing := by
  intro H countableH zero add phi
  let θ := leastMissing H
  have laws := exact_LeastMissingLaws H countableH
  have missing : θ ∉ H := laws.2.1
  have initialMember : ∀ x : O, x < θ → x ∈ H := laws.2.2
  have nonzero : θ ≠ 0 := fun h => missing (h ▸ zero)
  have principal : IsPrincipal (· + ·) θ := by
    apply isPrincipal_add_iff_add_lt_ne_self.mpr
    intro x hx y hy equal
    apply missing
    rw [← equal]
    exact add x (initialMember x hx) y (initialMember y hy)
  obtain zeroTheta | ⟨x, power⟩ := isPrincipal_add_iff_zero_or_omega0_opow.mp principal
  · exact False.elim (nonzero zeroTheta)
  have exponentLe : x ≤ θ := power ▸ right_le_opow x one_lt_omega0
  have exponentEqual : x = θ := by
    apply le_antisymm exponentLe
    by_contra notLe
    have smaller : x < θ := lt_of_not_ge notLe
    apply missing
    have value := phi 0 zero x (initialMember x smaller)
    simpa only [veblen_zero_apply, power] using value
  have fixed : ω ^ θ = θ := by simpa only [exponentEqual] using power
  by_contra notCritical
  have first : invVeblen₁ θ < θ := invVeblen₁_lt_iff.mpr ⟨nonzero, notCritical⟩
  have second : invVeblen₂ θ < θ := by simpa only [fixed] using invVeblen₂_lt θ
  apply missing
  have value := phi _ (initialMember _ first) _ (initialMember _ second)
  simpa only [veblen_invVeblen₁_invVeblen₂, fixed] using value

theorem exact_CountableCriticalCofinality : CountableCriticalCofinality := by
  intro b hb
  let S : Set O := Set.Iio (b + 1)
  let H := seedClosure S
  have countableH : H.Countable := seedCountable S
    (exact_CountableOrdinalPrefix (b + 1) ((Cardinal.isSuccLimit_omega 1).add_one_lt hb))
  have zero : (0 : O) ∈ H := seedContains S (Set.mem_insert 0 S)
  have laws := exact_LeastMissingLaws H countableH
  refine ⟨leastMissing H, ?_, laws.1,
    exact_CriticalClosureMissing H countableH zero (seedAdd S) (seedVeblen S)⟩
  by_contra notSmaller
  apply laws.2.1
  apply seedContains S
  apply Set.mem_insert_of_mem
  exact (lt_of_le_of_lt (le_of_not_gt notSmaller) (Order.lt_add_one_iff.mpr le_rfl))

theorem exact_OmegaOneStrongCritical : OmegaOneStrongCritical := by
  apply mem_range_gamma.mpr
  apply le_antisymm
  · apply (isNormal_veblen_zero.le_iff_forall_le (Cardinal.isSuccLimit_omega 1)).mpr
    intro b hb
    obtain ⟨g, bg, small, critical⟩ := exact_CountableCriticalCofinality b hb
    have fixed : veblen g 0 = g := mem_range_gamma.mp critical
    have less : veblen b 0 < veblen g 0 := veblen_lt_veblen_iff.mpr
      (Or.inr (Or.inl ⟨bg, veblen_pos⟩))
    exact (fixed ▸ less).le.trans small.le
  · exact left_le_veblen _ _

#print axioms exact_CountableOrdinalPrefix
#print axioms exact_CriticalClosureMissing
#print axioms exact_CountableCriticalCofinality
#print axioms exact_OmegaOneStrongCritical

end LogicLineages.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1
