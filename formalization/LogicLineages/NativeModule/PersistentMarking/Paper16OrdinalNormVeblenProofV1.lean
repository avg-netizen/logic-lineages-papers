module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormVeblenTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormPowerProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormPowerBasicsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormGenerationProofV2
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalOmegaCriticalProofV1
import LogicLineages.NativeModule.PersistentMarking.ActualCollapseNormProof
import LogicLineages.PersistentMarking.ActualOmegaTowerProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormVeblenProofV1

open Ordinal
open scoped Ordinal
open ActualCollapse Paper16OrdinalNormPowerProofV1 Paper16OrdinalNormPowerBasicsProofV1
open Paper16OrdinalHullNormGenerationProofV2 Paper16OrdinalOmegaCriticalProofV1
open Paper16OrdinalNormVeblenTargetsV1

private theorem criticalFixed (t : Ordinal.{0}) (critical : t ∈ Set.range gamma) : ω ^ t = t := by
  obtain ⟨i, rfl⟩ := critical
  simpa only [veblen_zero_apply, veblen_gamma_zero] using
    veblen_veblen_of_lt (gamma_pos : (0 : Ordinal.{0}) < gamma i) 0

theorem exact_EpsilonAboveOmegaEndpoint : EpsilonAboveOmegaEndpoint := by
  intro a fixed larger
  have fixedOmega : ω ^ (ω₁ : Ordinal.{0}) = ω₁ := criticalFixed _ exact_OmegaOneStrongCritical
  have principal : IsPrincipal (· + ·) a := fixed ▸ isPrincipal_add_omega0_opow a
  have absorbed : (ω₁ : Ordinal.{0}) + a = a := principal.add_eq_right larger
  have multiplication : (ω₁ : Ordinal.{0}) * a = a := by
    calc
      (ω₁ : Ordinal.{0}) * a = (ω ^ (ω₁ : Ordinal.{0})) * (ω ^ a) := by rw [fixedOmega, fixed]
      _ = ω ^ (ω₁ + a) := (opow_add ω ω₁ a).symm
      _ = a := by rw [absorbed, fixed]
  have fixedBase : ActualOmegaTower.omegaIndex ^ a = a := by
    change (ω₁ : Ordinal.{0}) ^ a = a
    rw [← fixedOmega, ← opow_mul, multiplication, fixed]
  exact ActualOmegaTower.exact_EndpointLeast a fixedBase.le

theorem exact_NormOmegaThreshold : NormOmegaThreshold := by
  intro t critical
  have wide : ω < t := by
    obtain ⟨i, hi⟩ := critical
    exact (omega0_lt_gamma i).trans_eq hi
  have positive : 0 < t := omega0_pos.trans wide
  have oneBound : (1 : Ordinal.{0}) < t := one_lt_omega0.trans wide
  have normOne : coefficientNorm 1 = 1 := exact_CountableCoefficientNorm 1 one_lt_index
  have result := exact_NormMonomialThreshold t positive 1 1 zero_lt_one one_lt_index
    (by simpa only [normOne] using oneBound) oneBound
  simpa only [opow_one, mul_one] using result

theorem exact_CoefficientNormVeblen : CoefficientNormVeblen := by
  intro t critical smallT x y below boundX boundY
  by_cases zero : x = 0
  · subst x
    simp only [veblen_zero_apply] at below ⊢
    exact exact_NormOmegaPowerThreshold t critical smallT y
      ((right_le_opow y one_lt_omega0).trans_lt below) boundY
  have epsilon : ω ^ veblen x y = veblen x y := by
    simpa only [veblen_zero_apply] using veblen_veblen_of_lt (pos_iff_ne_zero.mpr zero) y
  have atMost : veblen x y ≤ (ω₁ : Ordinal.{0}) := by
    apply le_of_not_gt
    intro larger
    exact (not_le_of_gt below) (exact_EpsilonAboveOmegaEndpoint (veblen x y) epsilon larger)
  rcases lt_or_eq_of_le atMost with small | equal
  · have smallX : x < (ω₁ : Ordinal.{0}) := (left_le_veblen x y).trans_lt small
    have smallY : y < (ω₁ : Ordinal.{0}) := (right_le_veblen x y).trans_lt small
    have xBound : x < t := by simpa only [exact_CountableCoefficientNorm x smallX] using boundX
    have yBound : y < t := by simpa only [exact_CountableCoefficientNorm y smallY] using boundY
    have fixedT := mem_range_gamma.mp critical
    have smaller : veblen x y < veblen t 0 := veblen_lt_veblen_iff.mpr
      (Or.inr (Or.inl ⟨xBound, by simpa only [fixedT] using yBound⟩))
    rw [exact_CountableCoefficientNorm (veblen x y) small]
    simpa only [fixedT] using smaller
  · rw [equal]
    exact exact_NormOmegaThreshold t critical

#print axioms exact_EpsilonAboveOmegaEndpoint
#print axioms exact_NormOmegaThreshold
#print axioms exact_CoefficientNormVeblen

end LogicLineages.PersistentMarking.Paper16OrdinalNormVeblenProofV1
