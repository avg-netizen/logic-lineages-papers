module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormPowerTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormDivModProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormPowerBasicsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormPowerProofV1

open Ordinal
open scoped Ordinal
open ActualCollapse Paper16OrdinalNormPowerTargetsV1 Paper16OrdinalNormDivModProofV1
open Paper16OrdinalNormPowerBasicsProofV1 Paper16OrdinalOmegaCriticalProofV1

private theorem criticalFixed (t : Ordinal.{0}) (critical : t ∈ Set.range gamma) : ω ^ t = t := by
  obtain ⟨i, rfl⟩ := critical
  simpa only [veblen_zero_apply, veblen_gamma_zero] using
    veblen_veblen_of_lt (gamma_pos : (0 : Ordinal.{0}) < gamma i) 0

theorem exact_NormOmegaPowerThreshold : NormOmegaPowerThreshold := by
  intro t critical smallT a below bound
  have positive : 0 < t := by obtain ⟨i, rfl⟩ := critical; exact gamma_pos
  have bounds := exact_NormDivModThreshold t critical smallT a below bound
  let B : Ordinal.{0} := ω₁
  let q := a / B
  let r := a % B
  have expansion : a = B * q + r := (div_add_mod a B).symm
  have fixedB : ω ^ B = B := criticalFixed _ exact_OmegaOneStrongCritical
  have coefficientBound : ω ^ r < t := by
    calc
      ω ^ r < ω ^ t := (isNormal_opow one_lt_omega0).strictMono bounds.2
      _ = t := criticalFixed t critical
  have power : ω ^ a = B ^ q * ω ^ r := by rw [expansion, opow_add, opow_mul, fixedB]
  rw [power]
  exact exact_NormMonomialThreshold t positive q (ω ^ r)
    (opow_pos r omega0_pos) (coefficientBound.trans smallT) bounds.1 coefficientBound

#print axioms exact_NormOmegaPowerThreshold

end LogicLineages.PersistentMarking.Paper16OrdinalNormPowerProofV1
