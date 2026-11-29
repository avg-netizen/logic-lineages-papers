module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalCountableGammaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalCountableGammaProofV1

open Ordinal Paper16OrdinalHullTargetsV1
open Paper16OrdinalOmegaCriticalProofV1 Paper16OrdinalCountableGammaTargetsV1

theorem exact_CountableGamma : CountableGamma := by
  intro a
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro _
    obtain ⟨g, _, small, ⟨i, rfl⟩⟩ := exact_CountableCriticalCofinality 0
      (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one)
    exact (monotone_gamma (show (0 : O) ≤ i from zero_le)).trans_lt small
  | add_one a ih =>
    intro ha
    have oldSmall := ih ((Order.lt_add_one_iff.mpr le_rfl).trans ha)
    obtain ⟨g, bigger, small, ⟨i, rfl⟩⟩ := exact_CountableCriticalCofinality (gamma a) oldSmall
    have indexBigger : a < i := strictMono_gamma.lt_iff_lt.mp bigger
    exact (monotone_gamma (Order.add_one_le_iff.mpr indexBigger)).trans_lt small
  | limit a limit ih =>
    intro ha
    letI : Countable (Set.Iio a) := (exact_CountableOrdinalPrefix a ha).to_subtype
    rw [isNormal_gamma.apply_of_isSuccLimit limit]
    exact Ordinal.iSup_lt_omega_one (fun b : Set.Iio a => ih b.val b.property (b.property.trans ha))

theorem exact_CountableVeblenDiagonal : CountableVeblenDiagonal := by
  intro a ha
  obtain ⟨g, bigger, small, critical⟩ := exact_CountableCriticalCofinality a ha
  have fixed := mem_range_gamma.mp critical
  have less : veblen a 0 < veblen g 0 := veblen_lt_veblen_iff.mpr
    (Or.inr (Or.inl ⟨bigger, veblen_pos⟩))
  exact (fixed ▸ less).trans small

theorem exact_CountableCriticalEnumeration : CountableCriticalEnumeration := by
  apply Set.Subset.antisymm
  · intro g hg
    obtain ⟨a, rfl⟩ := hg.1
    exact ⟨a, (show a ≤ gamma a from strictMono_gamma.le_apply).trans_lt hg.2, rfl⟩
  · rintro g ⟨a, small, rfl⟩
    exact ⟨⟨a, rfl⟩, exact_CountableGamma a small⟩

#print axioms exact_CountableGamma
#print axioms exact_CountableVeblenDiagonal
#print axioms exact_CountableCriticalEnumeration

end LogicLineages.PersistentMarking.Paper16OrdinalCountableGammaProofV1
