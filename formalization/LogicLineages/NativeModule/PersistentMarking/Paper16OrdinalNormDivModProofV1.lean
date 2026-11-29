module

public import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormPowerTargetsV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormPowerBasicsProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalNormAdditionProofV1
import LogicLineages.NativeModule.PersistentMarking.Paper16OrdinalHullNormGenerationProofV2
import LogicLineages.NativeModule.PersistentMarking.ActualCollapseNormProof

public section
namespace LogicLineages.PersistentMarking.Paper16OrdinalNormDivModProofV1

open Ordinal
open scoped Ordinal
open ActualCollapse Paper16OrdinalNormPowerTargetsV1 Paper16OrdinalNormPowerBasicsProofV1
open Paper16OrdinalNormAdditionProofV1 Paper16OrdinalHullNormGenerationProofV2

theorem exact_NormDivModThreshold : NormDivModThreshold := by
  intro t critical smallT a
  let B := ActualOmegaTower.omegaIndex
  have positive : 0 < t := by obtain ⟨i, rfl⟩ := critical; exact gamma_pos
  have basePositive : 0 < B := zero_lt_one.trans one_lt_index
  have normZero : coefficientNorm 0 = 0 := exact_CountableCoefficientNorm 0 zero_lt_omegaOne
  change a < ActualOmegaTower.endpoint → coefficientNorm a < t →
    coefficientNorm (a / B) < t ∧ a % B < t
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro below bound
    by_cases zero : a = 0
    · subst a
      simpa only [zero_div, zero_mod, normZero] using And.intro positive positive
    let e := log B a
    let c := a / B ^ e
    let r := a % B ^ e
    have cnf : CNF B a = (e, c) :: CNF B r := CNF.ne_zero zero
    have head : (e, c) ∈ CNF B a := by rw [cnf]; exact List.mem_cons_self
    have aEq : a = B ^ e * c + r := (div_add_mod a (B ^ e)).symm
    have remainder : r < B ^ e := mod_lt a (opow_ne_zero e basePositive.ne')
    have smaller : r < a := remainder.trans_le (opow_log_le_self B zero)
    have cPositive : 0 < c := CNF.snd_pos head
    have cSmall : c < B := CNF.snd_lt one_lt_index head
    obtain ⟨_, coefficient, exponent⟩ := entry_le below head
    have cBound : c < t := coefficient.trans_lt bound
    have exponentBound : coefficientNorm e < t := exponent.trans_lt bound
    have tailBound : coefficientNorm r < t := by
      rw [norm_eq]
      apply foldr_max_lt positive
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      have member : p ∈ CNF ActualOmegaTower.omegaIndex a := by
        rw [cnf]
        exact List.mem_cons_of_mem _ hp
      obtain ⟨_, hc, he⟩ := entry_le below member
      apply max_lt (hc.trans_lt bound)
      split
      · exact he.trans_lt bound
      · exact positive
    have prior := ih r smaller (smaller.trans below) tailBound
    by_cases zeroExponent : e = 0
    · have rZero : r = 0 := Order.lt_one_iff.mp (by simpa only [zeroExponent, opow_zero] using remainder)
      have equal : a = c := by simpa only [zeroExponent, opow_zero, one_mul, rZero, add_zero] using aEq
      rw [equal, div_eq_zero_of_lt cSmall, mod_eq_of_lt cSmall, normZero]
      exact ⟨positive, cBound⟩
    · have remove : 1 + (e - 1) = e :=
        Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr zeroExponent)
      have power : B ^ e = B * B ^ (e - 1) := by
        calc
          B ^ e = B ^ (1 + (e - 1)) := congrArg (fun v => B ^ v) remove.symm
          _ = B * B ^ (e - 1) := opow_one_add B (e - 1)
      let q := B ^ (e - 1) * c
      have factor : a = B * q + r := by rw [aEq, power, mul_assoc]
      have divEq : a / B = q + r / B := by rw [factor, mul_add_div _ basePositive.ne']
      have modEq : a % B = r % B := by rw [factor, mul_add_mod_self]
      have termBound : coefficientNorm q < t := exact_NormMonomialThreshold t positive (e - 1) c
        cPositive cSmall (exact_NormSubtractOneThreshold t critical e exponentBound) cBound
      have quotientLe : a / B ≤ a := (le_mul_right _ basePositive).trans (mul_div_le a B)
      have quotientBound := exact_CoefficientNormAddition t critical smallT q (r / B)
        (by rw [← divEq]; exact quotientLe.trans_lt below) termBound prior.1
      rw [divEq, modEq]
      exact ⟨quotientBound, prior.2⟩

#print axioms exact_NormDivModThreshold

end LogicLineages.PersistentMarking.Paper16OrdinalNormDivModProofV1
