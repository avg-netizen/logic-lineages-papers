module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullTargetsV1

/-! Initial concrete hull supplier. Frozen target SHA-256
97c5f416be0db097ecfce00a22ddf842e9cd5533b18c24f387d90ef153a031ae. -/

public section

namespace LogicLineages.PersistentMarking.Paper16OrdinalHullProofV1

open Paper16OrdinalHullTargetsV1

private theorem stageMonotone (Omega a : O) (previous : ∀ b : O, b < a → O) :
    Monotone (hullStage Omega a previous) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact Or.inl hx

theorem exact_HullClosure : HullClosure := by
  intro Omega a previous
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Set.mem_iUnion.mpr ⟨0, by simp only [hullStage, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or]⟩
  · exact Set.mem_iUnion.mpr ⟨0, by simp only [hullStage, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_true]⟩
  · intro x hx y hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    have hm' := stageMonotone Omega a previous (Nat.le_max_left m n) hm
    have hn' := stageMonotone Omega a previous (Nat.le_max_right m n) hn
    exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr (Or.inl ⟨x, hm', y, hn', rfl⟩)⟩
  · intro x hx y hy
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hy
    have hm' := stageMonotone Omega a previous (Nat.le_max_left m n) hm
    have hn' := stageMonotone Omega a previous (Nat.le_max_right m n) hn
    exact Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr (Or.inr (Or.inl ⟨x, hm', y, hn', rfl⟩))⟩
  · intro x hx smaller
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨n + 1, Or.inr (Or.inr (Or.inr ⟨x, hn, ?_⟩))⟩
    simp only [earlierValue, dif_pos smaller]

theorem exact_HullMinimality : HullMinimality := by
  intro Omega a previous H closed
  obtain ⟨zero, omega, add, veblen, previousClosed⟩ := closed
  have stages : ∀ n : Nat, hullStage Omega a previous n ⊆ H := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simp only [hullStage, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact zero
      · exact omega
    | succ n ih =>
      intro x hx
      rcases hx with hx | hx | hx | hx
      · exact ih hx
      · obtain ⟨y, hy, z, hz, rfl⟩ := hx
        exact add y (ih hy) z (ih hz)
      · obtain ⟨y, hy, z, hz, rfl⟩ := hx
        exact veblen y (ih hy) z (ih hz)
      · obtain ⟨y, hy, rfl⟩ := hx
        by_cases small : y < a
        · simpa only [earlierValue, dif_pos small] using previousClosed y (ih hy) small
        · simpa only [earlierValue, dif_neg small] using zero
  intro x hx
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
  exact stages n hn

theorem exact_HullCountability : HullCountability := by
  intro Omega a previous
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact (Set.countable_singleton Omega).insert 0
  | succ n ih =>
    exact ih.union ((ih.image2 ih (· + ·)).union
      ((ih.image2 ih Ordinal.veblen).union (ih.image (earlierValue a previous))))

#print axioms exact_HullClosure
#print axioms exact_HullMinimality
#print axioms exact_HullCountability

end LogicLineages.PersistentMarking.Paper16OrdinalHullProofV1
