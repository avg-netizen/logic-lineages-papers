module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalAugmentedEnumTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalAugmentedEnumProofV1

open Ordinal
open Paper16OrdinalAugmentedEnumTargetsV1

private theorem unbounded (F : O → O) (normal : Order.IsNormal F) :
    ¬ BddAbove (insert 0 (Set.range F)) := by
  intro bounded
  exact normal.strictMono.not_bddAbove_range_of_wellFoundedLT
    (bounded.mono (fun _ hx => Set.mem_insert_of_mem 0 hx))

theorem exact_AugmentedNormal : AugmentedNormal := by
  intro F normal
  have closed : DirSupClosed (insert 0 (Set.range F)) := by
    simpa only [Set.insert_eq] using (PartialOrder.dirSupClosed_singleton (0 : O)).union normal.dirSupClosed_range
  apply isNormal_enumOrd ?_ (unbounded F normal)
  intro t subset nonempty bounded
  apply closed subset nonempty ?_ (isLUB_csSup nonempty bounded)
  intro x hx y hy
  rcases le_total x y with h | h
  · exact ⟨y, hy, h, le_rfl⟩
  · exact ⟨x, hx, le_rfl, h⟩

theorem exact_AugmentedZero : AugmentedZero := by
  intro F
  apply le_antisymm
  · apply enumOrd_le_of_forall_lt (Set.mem_insert 0 (Set.range F))
    intro b hb
    exact False.elim (not_lt_of_ge (show (0 : O) ≤ b from zero_le) hb)
  · exact zero_le

private theorem positiveRange (F : O → O) (normal : Order.IsNormal F) (a : O) :
    augmentedEnum F (a + 1) ∈ Set.range F := by
  have normalG := exact_AugmentedNormal F normal
  have positive : (0 : O) < augmentedEnum F (a + 1) :=
    (Order.lt_add_one_iff.mpr (show 0 ≤ a from zero_le)).trans_le normalG.strictMono.le_apply
  rcases enumOrd_mem (unbounded F normal) (a + 1) with equal | member
  · exact False.elim (positive.ne' equal)
  · exact member

theorem exact_AugmentedBounds : AugmentedBounds := by
  intro F normal a
  have upper : ∀ a : O, augmentedEnum F a ≤ F a := by
    have smaller := enumOrd_le_of_subset normal.strictMono.not_bddAbove_range_of_wellFoundedLT
      (fun _ hx => Set.mem_insert_of_mem 0 hx)
    intro a
    simpa only [augmentedEnum, enumOrd_range normal.strictMono] using smaller a
  have normalG := exact_AugmentedNormal F normal
  refine ⟨upper a, ?_⟩
  induction a using Ordinal.limitRecOn with
  | zero =>
    obtain ⟨i, hi⟩ := positiveRange F normal 0
    exact (normal.monotone (show (0 : O) ≤ i from zero_le)).trans_eq hi
  | add_one a ih =>
    obtain ⟨i, hi⟩ := positiveRange F normal (a + 1)
    have smaller : F a < F i :=
      (ih.trans_lt (normalG.strictMono (Order.lt_add_one_iff.mpr le_rfl))).trans_eq hi.symm
    exact (normal.monotone (Order.add_one_le_iff.mpr (normal.strictMono.lt_iff_lt.mp smaller))).trans_eq hi
  | limit a limit ih =>
    apply (normal.le_iff_forall_le limit).mpr
    intro b hb
    exact (ih b hb).trans (normalG.monotone
      ((limit.add_one_lt hb).le.trans (Order.lt_add_one_iff.mpr le_rfl).le))

theorem exact_AugmentedLimit : AugmentedLimit := by
  intro F normal a limit
  apply le_antisymm (exact_AugmentedBounds F normal a).1
  apply (normal.le_iff_forall_le limit).mpr
  intro b hb
  exact (exact_AugmentedBounds F normal b).2.trans
    ((exact_AugmentedNormal F normal).monotone (limit.add_one_lt hb).le)

theorem exact_AugmentedPositiveFixed : AugmentedPositiveFixed := by
  intro F normal limits a nonzero
  constructor
  · intro fixed
    have member := enumOrd_mem (unbounded F normal) a
    have inRange : a ∈ Set.range F := by
      change augmentedEnum F a ∈ insert 0 (Set.range F) at member
      rw [fixed] at member
      exact (Set.mem_insert_iff.mp member).resolve_left nonzero
    obtain ⟨i, hi⟩ := inRange
    have limit : Order.IsSuccLimit a := hi ▸ limits i
    exact (exact_AugmentedLimit F normal a limit).symm.trans fixed
  · intro fixed
    have limit : Order.IsSuccLimit a := fixed ▸ limits a
    exact (exact_AugmentedLimit F normal a limit).trans fixed

#print axioms exact_AugmentedNormal
#print axioms exact_AugmentedZero
#print axioms exact_AugmentedBounds
#print axioms exact_AugmentedLimit
#print axioms exact_AugmentedPositiveFixed

end LogicLineages.PersistentMarking.Paper16OrdinalAugmentedEnumProofV1
