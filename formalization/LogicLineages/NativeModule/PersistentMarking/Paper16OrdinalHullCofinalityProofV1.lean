module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCofinalityTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullInitialProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullOrderProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullCollapseProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullProofV1

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullCofinalityProofV1

open Ordinal
open Paper16OrdinalHullTargetsV1 Paper16OrdinalHullProofV1
open Paper16OrdinalHullCollapseTargetsV1 Paper16OrdinalHullCollapseProofV1
open Paper16OrdinalHullOrderTargetsV1 Paper16OrdinalHullOrderProofV1
open Paper16OrdinalHullInitialProofV1 Paper16OrdinalHullCofinalityTargetsV1

theorem exact_HullCofinalUnion : HullCofinalUnion := by
  intro Λ a monotone bounded cofinal
  let previous : ∀ b : O, b < Λ → O := fun b _ => recursiveCollapse ω₁ b
  have stages : ∀ n : Nat, hullStage ω₁ Λ previous n ⊆ ⋃ m : Nat, recursiveHull ω₁ (a m) := by
    intro n
    induction n with
    | zero =>
      intro x member
      simp only [hullStage, Set.mem_insert_iff, Set.mem_singleton_iff] at member
      have closed := exact_HullClosure ω₁ (a 0) (fun b _ => recursiveCollapse ω₁ b)
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      rcases member with rfl | rfl
      · exact closed.1
      · exact closed.2.1
    | succ n ih =>
      intro x member
      rcases member with member | member | member | member
      · exact ih member
      · obtain ⟨y, hy, z, hz, rfl⟩ := member
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ih hy)
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ih hz)
        have left := exact_HullIndexMonotonicity ω₁ (monotone (Nat.le_max_left i j)) hi
        have right := exact_HullIndexMonotonicity ω₁ (monotone (Nat.le_max_right i j)) hj
        have closed := exact_HullClosure ω₁ (a (max i j)) (fun b _ => recursiveCollapse ω₁ b)
        exact Set.mem_iUnion.mpr ⟨max i j, closed.2.2.1 y left z right⟩
      · obtain ⟨y, hy, z, hz, rfl⟩ := member
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ih hy)
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (ih hz)
        have left := exact_HullIndexMonotonicity ω₁ (monotone (Nat.le_max_left i j)) hi
        have right := exact_HullIndexMonotonicity ω₁ (monotone (Nat.le_max_right i j)) hj
        have closed := exact_HullClosure ω₁ (a (max i j)) (fun b _ => recursiveCollapse ω₁ b)
        exact Set.mem_iUnion.mpr ⟨max i j, closed.2.2.2.1 y left z right⟩
      · obtain ⟨y, hy, rfl⟩ := member
        by_cases below : y < Λ
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ih hy)
          obtain ⟨j, hj⟩ := cofinal y below
          have later := exact_HullIndexMonotonicity ω₁ (monotone (Nat.le_max_left i j)) hi
          have small := hj.trans_le (monotone (Nat.le_max_right i j))
          have closed := exact_HullClosure ω₁ (a (max i j)) (fun b _ => recursiveCollapse ω₁ b)
          refine Set.mem_iUnion.mpr ⟨max i j, ?_⟩
          simpa only [earlierValue, dif_pos below, previous, recursiveHull] using
            closed.2.2.2.2 y later small
        · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
          simpa only [earlierValue, dif_neg below, recursiveHull] using
            (exact_HullClosure ω₁ (a 0) (fun b _ => recursiveCollapse ω₁ b)).1
  apply Set.Subset.antisymm
  · intro x member
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp member
    exact stages n hn
  · intro x member
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp member
    exact exact_HullIndexMonotonicity ω₁ (bounded n) hn

theorem exact_HullCollapseCofinality : HullCollapseCofinality := by
  intro Λ a monotone bounded cofinal
  let θ : O := ⨆ n : Nat, recursiveCollapse ω₁ (a n)
  have small : θ < ω₁ := Ordinal.iSup_lt_omega_one fun n =>
    (exact_RecursiveCollapseLaws ω₁ (a n)).2.1
  have below : θ ≤ recursiveCollapse ω₁ Λ := Ordinal.iSup_le fun n =>
    exact_HullCollapseMonotonicity ω₁ (bounded n)
  apply le_antisymm ?_ below
  by_contra notLe
  have strict : θ < recursiveCollapse ω₁ Λ := lt_of_not_ge notLe
  have member := (exact_RecursiveCollapseLaws ω₁ Λ).2.2.2 θ strict
  change θ ∈ recursiveHull ω₁ Λ at member
  rw [exact_HullCofinalUnion Λ a monotone bounded cofinal] at member
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp member
  have memberCountable : θ ∈ recursiveHull ω₁ (a n) ∩ Set.Iio ω₁ := ⟨hn, small⟩
  rw [exact_HullCountableInitialSegment (a n)] at memberCountable
  exact (not_lt_of_ge (Ordinal.le_iSup (fun n => recursiveCollapse ω₁ (a n)) n)) memberCountable

#print axioms exact_HullCofinalUnion
#print axioms exact_HullCollapseCofinality

end LogicLineages.PersistentMarking.Paper16OrdinalHullCofinalityProofV1
