module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullInitialTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullOrderProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullInitialProofV1

open Ordinal
open scoped Ordinal
open Paper16OrdinalHullTargetsV1
open Paper16OrdinalHullCollapseTargetsV1 Paper16OrdinalHullCollapseProofV1
open Paper16OrdinalHullOrderTargetsV1 Paper16OrdinalHullOrderProofV1
open Paper16OrdinalHullCriticalProofV1 Paper16OrdinalHullInitialTargetsV1

private theorem gammaAddClosed (g x y : O) (hx : x < gamma g) (hy : y < gamma g) :
    x + y < gamma g := by
  have fixed := veblen_veblen_of_lt (show (0 : O) < gamma g from gamma_pos) 0
  rw [veblen_gamma_zero, veblen_zero_apply] at fixed
  have principal := isPrincipal_add_omega0_opow (gamma g)
  rw [fixed] at principal
  exact principal hx hy

private theorem gammaVeblenClosed (g x y : O) (hx : x < gamma g) (hy : y < gamma g) :
    veblen x y < gamma g := by
  have fixed := veblen_veblen_of_lt hx 0
  rw [veblen_gamma_zero] at fixed
  have smaller := veblen_right_strictMono x hy
  rwa [fixed] at smaller

theorem exact_HullCountableInitialSegment : HullCountableInitialSegment := by
  intro a
  let previous : ∀ b : O, b < a → O := fun b _ => recursiveCollapse ω₁ b
  have laws := exact_RecursiveCollapseLaws ω₁ a
  obtain ⟨g, critical⟩ := exact_HullCollapseStrongCritical ω₁ a
  have addClosed : ∀ x : O, x < recursiveCollapse ω₁ a →
      ∀ y : O, y < recursiveCollapse ω₁ a → x + y < recursiveCollapse ω₁ a := by
    intro x hx y hy
    rw [← critical] at hx hy ⊢
    exact gammaAddClosed g x y hx hy
  have veblenClosed : ∀ x : O, x < recursiveCollapse ω₁ a →
      ∀ y : O, y < recursiveCollapse ω₁ a → veblen x y < recursiveCollapse ω₁ a := by
    intro x hx y hy
    rw [← critical] at hx hy ⊢
    exact gammaVeblenClosed g x y hx hy
  have stages : ∀ n : Nat, ∀ x : O, x ∈ hullStage ω₁ a previous n →
      x < ω₁ → x < recursiveCollapse ω₁ a := by
    intro n
    induction n with
    | zero =>
      intro x member small
      simp only [hullStage, Set.mem_insert_iff, Set.mem_singleton_iff] at member
      rcases member with rfl | rfl
      · exact laws.1
      · exact False.elim ((lt_irrefl ω₁) small)
    | succ n ih =>
      intro x member small
      rcases member with member | member | member | member
      · exact ih x member small
      · obtain ⟨y, hy, z, hz, rfl⟩ := member
        exact addClosed y (ih y hy ((le_self_add : y ≤ y + z).trans_lt small))
          z (ih z hz ((le_add_self : z ≤ y + z).trans_lt small))
      · obtain ⟨y, hy, z, hz, rfl⟩ := member
        exact veblenClosed y (ih y hy ((left_le_veblen y z).trans_lt small))
          z (ih z hz ((right_le_veblen y z).trans_lt small))
      · obtain ⟨y, hy, rfl⟩ := member
        by_cases below : y < a
        · have memberHull : y ∈ recursiveHull ω₁ a := Set.mem_iUnion.mpr ⟨n, hy⟩
          simpa only [earlierValue, dif_pos below, previous] using
            exact_HullCollapseMemberStrict ω₁ y a below memberHull
        · simpa only [earlierValue, dif_neg below] using laws.1
  ext x
  constructor
  · intro member
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp member.1
    exact stages n x hn member.2
  · intro smaller
    exact ⟨laws.2.2.2 x smaller, smaller.trans laws.2.1⟩

#print axioms exact_HullCountableInitialSegment

end LogicLineages.PersistentMarking.Paper16OrdinalHullInitialProofV1
