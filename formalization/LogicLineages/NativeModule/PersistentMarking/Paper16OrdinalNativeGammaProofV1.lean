module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeGammaTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalCountableGammaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeNfpProofV1
import all LogicLineages.PersistentMarking.OrdinalArithmeticOrbitProof
import all LogicLineages.PersistentMarking.OrdinalOmegaOrbitProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeGammaProofV1

open Ordinal
open scoped Ordinal Cardinal
open OrdinalRealizationTargets OrdinalOmegaOrbitProof OrdinalArithmeticOrbitProof
open Paper16OrdinalOmegaCriticalProofV1 Paper16OrdinalCountableGammaProofV1
open Paper16OrdinalNativeNfpProofV1 Paper16OrdinalNativeGammaTargetsV1

private theorem valueSmall (a : CountableOrdinal) : a.val < ω₁ := by
  letI : Countable (Set.Iio a.val) := a.property
  have bound : #(Set.Iio a.val) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0] at bound
  exact Cardinal.lt_omega_iff_card_lt.mpr (Cardinal.lt_aleph_one_iff.mpr bound)

private theorem gammaNextLeast (f : CountableOrdinal → CountableOrdinal)
    (hf : ∀ a, (f a).val = veblen a.val 0) (z : CountableOrdinal) :
    IsLeast {g : Ordinal.{0} | z.val < g ∧ g ∈ Set.range gamma}
      (fixValue successorValue f z).val := by
  simpa only [mem_range_gamma] using
    exact_NativeNormalFixLeast (fun a => veblen a 0) isNormal_veblen_zero
      successorValue f (fun _ => rfl) hf z

theorem exact_NativeGammaNextExists : NativeGammaNextExists := by
  let f : CountableOrdinal → CountableOrdinal := fun a =>
    ⟨veblen a.val 0,
      (exact_CountableOrdinalPrefix _ (exact_CountableVeblenDiagonal _ (valueSmall a))).to_subtype⟩
  refine ⟨f, fun _ => rfl, ?_⟩
  exact gammaNextLeast f (fun _ => rfl)

theorem exact_NativeGammaBaseAtOmega : NativeGammaBaseAtOmega := by
  intro f hf
  have least := gammaNextLeast f hf omegaValue
  have upper : (fixValue successorValue f omegaValue).val ≤ gamma 0 :=
    least.2 ⟨omega0_lt_gamma 0, ⟨0, rfl⟩⟩
  obtain ⟨i, hi⟩ := least.1.2
  apply le_antisymm upper
  rw [← hi]
  exact monotone_gamma (show (0 : Ordinal.{0}) ≤ i from zero_le)

#print axioms exact_NativeGammaNextExists
#print axioms exact_NativeGammaBaseAtOmega

end LogicLineages.PersistentMarking.Paper16OrdinalNativeGammaProofV1
