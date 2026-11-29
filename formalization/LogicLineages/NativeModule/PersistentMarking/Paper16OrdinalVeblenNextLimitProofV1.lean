module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalVeblenNextLimitTargetsV1

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalVeblenNextLimitProofV1

open Ordinal
open OrdinalRealizationTargets OrdinalNativeIterationTargets
open Paper16OrdinalVeblenNextLimitTargetsV1

theorem exact_VeblenRangeIndexSubset : VeblenRangeIndexSubset := by
  intro i j smaller g member
  rcases smaller.eq_or_lt with equal | less
  · simpa only [equal] using member
  have nonzero : j ≠ 0 := (zero_le.trans_lt less).ne'
  have fixed := (mem_range_veblen nonzero).mp member i less
  exact ⟨g, fixed⟩

theorem exact_CountableVeblenNextLimit : CountableVeblenNextLimit := by
  intro lim limit z f laws
  letI : Countable (EarlierStages lim) := lim.property
  letI : Nonempty (EarlierStages lim) := ⟨⟨0, limit.pos⟩⟩
  let H : Ordinal.{0} := ⨆ b, f b
  have absorb : 1 + lim.val = lim.val := one_add_of_omega0_le (omega0_le_of_isSuccLimit limit)
  have indices : ∀ b : EarlierStages lim, 1 + b.val < lim.val := by
    intro b
    simpa only [absorb] using (isNormal_add_right 1).strictMono b.property
  have above : z < H :=
    (laws ⟨0, limit.pos⟩).1.1.trans_le (Ordinal.le_iSup f ⟨0, limit.pos⟩)
  have closed : ∀ x < lim.val, veblen x H = H := by
    intro x hx
    apply le_antisymm
    · change veblen x (⨆ b, f b) ≤ ⨆ b, f b
      rw [(isNormal_veblen x).map_iSup Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le
      intro b
      let c : EarlierStages lim :=
        ⟨max x b.val + 1, limit.add_one_lt (max_lt hx b.property)⟩
      have bc : b.val ≤ c.val :=
        (le_max_right x b.val).trans (Order.lt_add_one_iff.mpr le_rfl).le
      have indexOrder : 1 + b.val ≤ 1 + c.val := (isNormal_add_right 1).monotone bc
      have fb : f b ≤ f c := (laws b).2
        ⟨(laws c).1.1, exact_VeblenRangeIndexSubset _ _ indexOrder (laws c).1.2⟩
      have xc : x < 1 + c.val :=
        ((le_max_left x b.val).trans_lt (Order.lt_add_one_iff.mpr le_rfl)).trans_le le_add_self
      have positive : (0 : Ordinal.{0}) < 1 + c.val := zero_lt_one.trans_le le_self_add
      have fixed := (mem_range_veblen positive.ne').mp (laws c).1.2 x xc
      exact ((isNormal_veblen x).monotone fb).trans
        (fixed.trans_le (Ordinal.le_iSup f c))
    · exact (isNormal_veblen x).strictMono.le_apply
  refine ⟨⟨above, (mem_range_veblen limit.pos.ne').mpr closed⟩, ?_⟩
  intro g hg
  apply Ordinal.iSup_le
  intro b
  exact (laws b).2 ⟨hg.1, exact_VeblenRangeIndexSubset _ _ (indices b).le hg.2⟩

#print axioms exact_VeblenRangeIndexSubset
#print axioms exact_CountableVeblenNextLimit

end LogicLineages.PersistentMarking.Paper16OrdinalVeblenNextLimitProofV1
