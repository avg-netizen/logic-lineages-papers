module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeGammaOrbitTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeGammaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNativeNfpProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalCountableGammaProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1
import all LogicLineages.PersistentMarking.OrdinalArithmeticOrbitProof
import all LogicLineages.PersistentMarking.OrdinalOmegaOrbitProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNativeGammaOrbitProofV1

open Ordinal
open scoped Ordinal Cardinal
open OrdinalRealizationTargets OrdinalNativeIterationTargets OrdinalNativeOrbitProof
open OrdinalArithmeticOrbitProof OrdinalOmegaOrbitProof
open Paper16OrdinalNativeGammaProofV1 Paper16OrdinalNativeNfpProofV1
open Paper16OrdinalCountableGammaProofV1 Paper16OrdinalOmegaCriticalProofV1
open Paper16OrdinalNativeGammaOrbitTargetsV1

private theorem valueSmall (a : CountableOrdinal) : a.val < ω₁ := by
  letI : Countable (Set.Iio a.val) := a.property
  have bound : #(Set.Iio a.val) ≤ ℵ₀ := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0] at bound
  exact Cardinal.lt_omega_iff_card_lt.mpr (Cardinal.lt_aleph_one_iff.mpr bound)

private theorem nextOnGamma (f : CountableOrdinal → CountableOrdinal)
    (hf : ∀ a, (f a).val = veblen a.val 0) (z : CountableOrdinal)
    (a : Ordinal.{0}) (hz : z.val = gamma a) :
    (gammaNext f z).val = gamma (a + 1) := by
  have least : IsLeast {g : Ordinal.{0} | z.val < g ∧ g ∈ Set.range gamma}
      (gammaNext f z).val := by
    simpa only [gammaNext, mem_range_gamma] using
      exact_NativeNormalFixLeast (fun a => veblen a 0) isNormal_veblen_zero
        successorValue f (fun _ => rfl) hf z
  have upper : (gammaNext f z).val ≤ gamma (a + 1) :=
    least.2 ⟨hz ▸ strictMono_gamma (Order.lt_add_one_iff.mpr le_rfl), ⟨a + 1, rfl⟩⟩
  obtain ⟨i, hi⟩ := least.1.2
  have bigger : gamma a < gamma i := by
    simpa only [hz, hi] using least.1.1
  have index : a + 1 ≤ i := Order.add_one_le_iff.mpr (strictMono_gamma.lt_iff_lt.mp bigger)
  exact le_antisymm upper ((monotone_gamma index).trans_eq hi)

theorem exact_NativeGammaOrbit : NativeGammaOrbit := by
  intro f hf a
  have equations := orbitEquations .base (gammaNext f) (gammaBase f)
  have allStages : ∀ p : Ordinal.{0}, ∀ count : Countable {b : Ordinal.{0} // b < p},
      (orbit .base (gammaNext f) (gammaBase f) ⟨p, count⟩).val = gamma p := by
    intro p
    induction p using Ordinal.limitRecOn with
    | zero =>
      intro count
      rw [equations.1 ⟨0, count⟩ rfl]
      exact exact_NativeGammaBaseAtOmega f hf
    | add_one p ih =>
      intro count
      let stage : CountableOrdinal := ⟨p + 1, count⟩
      let previous := earlierStage stage ⟨p, Order.lt_add_one_iff.mpr le_rfl⟩
      change (orbit .base (gammaNext f) (gammaBase f) stage).val = gamma (p + 1)
      rw [equations.2.1 previous stage rfl]
      exact nextOnGamma f hf _ p (ih previous.property)
    | limit p limit ih =>
      intro count
      let stage : CountableOrdinal := ⟨p, count⟩
      letI : Countable (EarlierStages stage) := count
      have value := equations.2.2 stage limit
      change (orbit .base (gammaNext f) (gammaBase f) stage).val =
        ⨆ b : EarlierStages stage, (orbit .base (gammaNext f) (gammaBase f) (earlierStage stage b)).val at value
      change (orbit .base (gammaNext f) (gammaBase f) stage).val = gamma p
      calc
        _ = ⨆ b : EarlierStages stage,
            (orbit .base (gammaNext f) (gammaBase f) (earlierStage stage b)).val := value
        _ = ⨆ b : EarlierStages stage, gamma b.val := by
          exact congrArg (fun g : EarlierStages stage → Ordinal.{0} => ⨆ b, g b)
            (funext fun b => ih b.val b.property (earlierStage stage b).property)
        _ = gamma p := (isNormal_gamma.apply_of_isSuccLimit limit).symm
  exact allStages a.val a.property

theorem exact_NativeGammaCriticalClass : NativeGammaCriticalClass := by
  intro f hf g
  constructor
  · rintro ⟨a, ha⟩
    have same := exact_NativeGammaOrbit f hf a
    refine ⟨⟨a.val, same.symm.trans ha⟩, ?_⟩
    exact (ha ▸ same.symm) ▸ exact_CountableGamma a.val (valueSmall a)
  · rintro ⟨⟨a, ha⟩, small⟩
    have smallIndex : a < ω₁ := (show a ≤ gamma a from strictMono_gamma.le_apply).trans_lt
      (ha ▸ small)
    let index : CountableOrdinal := ⟨a, (exact_CountableOrdinalPrefix a smallIndex).to_subtype⟩
    exact ⟨index, (exact_NativeGammaOrbit f hf index).trans ha⟩

theorem exact_NativeGammaCriticalClassExists : NativeGammaCriticalClassExists := by
  obtain ⟨f, hf, _⟩ := exact_NativeGammaNextExists
  exact ⟨f, hf, exact_NativeGammaCriticalClass f hf⟩

#print axioms exact_NativeGammaOrbit
#print axioms exact_NativeGammaCriticalClass
#print axioms exact_NativeGammaCriticalClassExists

end LogicLineages.PersistentMarking.Paper16OrdinalNativeGammaOrbitProofV1
